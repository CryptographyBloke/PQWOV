/-
PQ-WOV Lean formalization — Level 2: the decision-MPC Boolean circuit.

Spec mapping: spec/pq-wov-spec.md §4.5 (circuit `DecCirc`); prototype/src/circuit.rs
(`build_dec_circuit`, Wallace CSA layers + ripple adder + public-threshold comparator).

Bit vectors are LSB-first `List Bool`. The circuit uses only full adders / full subtractors;
in the MPC every such cell costs 2 secure products (resp. 1 when one input is public).
-/
import Mathlib

namespace PQWOV.Circ

/-- Value of an LSB-first bit list. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bval bs

@[simp] lemma bval_nil : bval [] = 0 := rfl
@[simp] lemma bval_cons (b : Bool) (bs : List Bool) : bval (b :: bs) = b.toNat + 2 * bval bs := rfl

lemma bval_lt (bs : List Bool) : bval bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [bval_cons, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    omega

/-- `n` low bits of `x`. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: toBits n (x / 2)

@[simp] lemma toBits_length (n x : ℕ) : (toBits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [toBits, ih]

lemma bval_toBits (n x : ℕ) : bval (toBits n x) = x % 2 ^ n := by
  induction n generalizing x with
  | zero => simp [toBits, Nat.mod_one]
  | succ n ih =>
    simp only [toBits, bval_cons, ih, pow_succ]
    have h2 : (x % 2 == 1).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h2, mul_comm (2 ^ n) 2, Nat.mod_mul]

/-- `bval` of all-zero vectors. -/
@[simp] lemma bval_replicate_false (n : ℕ) : bval (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-! ### Cells -/

/-- Full adder: `x + y + c = s + 2 c'`. In arithmetic encoding over `Z_p` with bits in `{0,1}`,
it costs two products: `xy` and `(x ⊕ y) c`. -/
def fa (x y c : Bool) : Bool × Bool := (xor (xor x y) c, (x && y) || (c && xor x y))

lemma fa_spec (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (fa x y c).1.toNat + 2 * (fa x y c).2.toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- Ripple-carry adder on equal-length operands: returns (sum bits, carry-out). -/
def ripple : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, c =>
      let r := ripple xs ys (fa x y c).2
      ((fa x y c).1 :: r.1, r.2)
  | _, _, c => ([], c)

theorem ripple_spec : ∀ (xs ys : List Bool) (c : Bool), xs.length = ys.length →
    bval xs + bval ys + c.toNat
      = bval (ripple xs ys c).1 + 2 ^ xs.length * (ripple xs ys c).2.toNat
  | [], [], c, _ => by simp [ripple]
  | x :: xs, y :: ys, c, h => by
    have hl : xs.length = ys.length := by simpa using h
    have ih := ripple_spec xs ys (fa x y c).2 hl
    have hf := fa_spec x y c
    simp only [ripple, bval_cons, List.length_cons, pow_succ]
    nlinarith [ih, hf]

lemma ripple_length : ∀ (xs ys : List Bool) (c : Bool), xs.length = ys.length →
    (ripple xs ys c).1.length = xs.length
  | [], [], _, _ => by simp [ripple]
  | _ :: xs, _ :: ys, c, h => by
    simp only [ripple, List.length_cons]
    rw [ripple_length xs ys _ (by simpa using h)]

/-- Sum of two equal-length operands modulo `2^len` (carry-out dropped). -/
theorem ripple_mod (xs ys : List Bool) (h : xs.length = ys.length) :
    bval (ripple xs ys false).1 = (bval xs + bval ys) % 2 ^ xs.length := by
  have hs := ripple_spec xs ys false h
  have hlt := bval_lt (ripple xs ys false).1
  rw [ripple_length xs ys false h] at hlt
  simp only [Bool.toNat_false, add_zero] at hs
  rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ### Carry-save (3:2) compression modulo `2^len` -/

/-- Bitwise 3:2 compressor: per position a full adder. -/
def csaRaw : List Bool → List Bool → List Bool → List Bool × List Bool
  | x :: xs, y :: ys, z :: zs =>
      let r := csaRaw xs ys zs
      ((fa x y z).1 :: r.1, (fa x y z).2 :: r.2)
  | _, _, _ => ([], [])

lemma csaRaw_spec : ∀ (xs ys zs : List Bool), xs.length = ys.length → ys.length = zs.length →
    bval xs + bval ys + bval zs = bval (csaRaw xs ys zs).1 + 2 * bval (csaRaw xs ys zs).2
  | [], [], [], _, _ => by simp [csaRaw]
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    have ih := csaRaw_spec xs ys zs (by simpa using h1) (by simpa using h2)
    have hf := fa_spec x y z
    simp only [csaRaw, bval_cons]
    nlinarith [ih, hf]

lemma csaRaw_length : ∀ (xs ys zs : List Bool), xs.length = ys.length → ys.length = zs.length →
    (csaRaw xs ys zs).1.length = xs.length ∧ (csaRaw xs ys zs).2.length = xs.length
  | [], [], [], _, _ => by simp [csaRaw]
  | _ :: xs, _ :: ys, _ :: zs, h1, h2 => by
    have := csaRaw_length xs ys zs (by simpa using h1) (by simpa using h2)
    simp only [csaRaw, List.length_cons]; omega

/-- Shift left by one inside a fixed width (top bit dropped). -/
def shl1 (cs : List Bool) : List Bool := (false :: cs).take cs.length

lemma bval_take : ∀ (n : ℕ) (bs : List Bool), bval (bs.take n) = bval bs % 2 ^ n
  | 0, bs => by simp [Nat.mod_one]
  | n + 1, [] => by simp
  | n + 1, b :: bs => by
    simp only [List.take_succ_cons, bval_cons, bval_take n bs, pow_succ]
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    rw [mul_comm (2 ^ n) 2, Nat.mod_mul]
    have h1 : (b.toNat + 2 * bval bs) % 2 = b.toNat := by omega
    have h2 : (b.toNat + 2 * bval bs) / 2 = bval bs := by omega
    rw [h1, h2]

lemma shl1_length (cs : List Bool) : (shl1 cs).length = cs.length := by
  simp [shl1]

lemma bval_shl1 (cs : List Bool) : bval (shl1 cs) = (2 * bval cs) % 2 ^ cs.length := by
  simp [shl1, bval_take]

/-- 3:2 compression modulo `2^len`: two outputs of the same width. -/
def csa (xs ys zs : List Bool) : List Bool × List Bool :=
  ((csaRaw xs ys zs).1, shl1 (csaRaw xs ys zs).2)

lemma csa_spec (xs ys zs : List Bool) (h1 : xs.length = ys.length) (h2 : ys.length = zs.length) :
    (bval (csa xs ys zs).1 + bval (csa xs ys zs).2) % 2 ^ xs.length
      = (bval xs + bval ys + bval zs) % 2 ^ xs.length ∧
    (csa xs ys zs).1.length = xs.length ∧ (csa xs ys zs).2.length = xs.length := by
  obtain ⟨hl1, hl2⟩ := csaRaw_length xs ys zs h1 h2
  refine ⟨?_, hl1, by simp [csa, shl1_length, hl2]⟩
  simp only [csa, bval_shl1, hl2]
  rw [csaRaw_spec xs ys zs h1 h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ### Wallace layering of `a` operands (matches the prototype's dataflow order) -/

/-- One Wallace layer: compress consecutive triples, pass the remainder through. -/
def layer : List (List Bool) → List (List Bool)
  | x :: y :: z :: rest => (csa x y z).1 :: (csa x y z).2 :: layer rest
  | rest => rest

/-- Sum of the values of a list of operands. -/
def vsum (ops : List (List Bool)) : ℕ := (ops.map bval).sum

def AllLen (n : ℕ) (ops : List (List Bool)) : Prop := ∀ o ∈ ops, o.length = n

lemma layer_spec (n : ℕ) : ∀ ops : List (List Bool), AllLen n ops →
    vsum (layer ops) % 2 ^ n = vsum ops % 2 ^ n ∧ AllLen n (layer ops)
  | x :: y :: z :: rest, h => by
    have hx := h x (by simp); have hy := h y (by simp); have hz := h z (by simp)
    have hr : AllLen n rest := fun o ho => h o (by simp [ho])
    obtain ⟨ih1, ih2⟩ := layer_spec n rest hr
    obtain ⟨hc, hl1, hl2⟩ := csa_spec x y z (by omega) (by omega)
    rw [hx] at hc hl1 hl2
    refine ⟨?_, ?_⟩
    · simp only [layer, vsum, List.map_cons, List.sum_cons] at ih1 ⊢
      rw [show bval (csa x y z).1 + (bval (csa x y z).2 + (List.map bval (layer rest)).sum)
            = (bval (csa x y z).1 + bval (csa x y z).2) + (List.map bval (layer rest)).sum by ring,
        show bval x + (bval y + (bval z + (List.map bval rest).sum))
            = (bval x + bval y + bval z) + (List.map bval rest).sum by ring,
        Nat.add_mod, hc, ih1, ← Nat.add_mod]
    · intro o ho
      simp only [layer, List.mem_cons] at ho
      rcases ho with rfl | rfl | ho
      · exact hl1
      · exact hl2
      · exact ih2 o ho
  | [], h => ⟨rfl, h⟩
  | [x], h => ⟨rfl, h⟩
  | [x, y], h => ⟨rfl, h⟩

lemma layer_length_lt : ∀ ops : List (List Bool), 3 ≤ ops.length → (layer ops).length < ops.length
  | x :: y :: z :: rest, _ => by
    simp only [layer, List.length_cons]
    rcases Nat.lt_or_ge rest.length 3 with h | h
    · match rest, h with
      | [], _ => simp [layer]
      | [_], _ => simp [layer]
      | [_, _], _ => simp [layer]
    · have := layer_length_lt rest h; omega

/-- Reduce to at most two operands by repeated Wallace layers, then ripple-add. -/
def addMany (n : ℕ) (ops : List (List Bool)) : List Bool :=
  if h : 3 ≤ ops.length then
    have := layer_length_lt ops h
    addMany n (layer ops)
  else
    match ops with
    | [] => List.replicate n false
    | [x] => x
    | x :: y :: _ => (ripple x y false).1
termination_by ops.length

theorem addMany_spec (n : ℕ) : ∀ ops : List (List Bool), AllLen n ops →
    bval (addMany n ops) = vsum ops % 2 ^ n ∧ (addMany n ops).length = n := by
  intro ops
  induction ops using (measure List.length).wf.induction with
  | h ops ih =>
    intro hops
    rw [addMany]
    split_ifs with h3
    · obtain ⟨hs, hl⟩ := layer_spec n ops hops
      obtain ⟨r1, r2⟩ := ih (layer ops) (layer_length_lt ops h3) hl
      exact ⟨by rw [r1, hs], r2⟩
    · match ops, h3, hops with
      | [], _, _ =>
        exact ⟨by simp [vsum], by simp⟩
      | [x], _, hx =>
        have hxl := hx x (by simp)
        refine ⟨?_, hxl⟩
        simp only [vsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have := bval_lt x; rw [hxl] at this; exact (Nat.mod_eq_of_lt this).symm
      | [x, y], _, hxy =>
        have hxl := hxy x (by simp); have hyl := hxy y (by simp)
        refine ⟨?_, by rw [ripple_length x y false (by omega), hxl]⟩
        rw [ripple_mod x y (by omega), hxl]
        simp [vsum]
      | _ :: _ :: _ :: _, h3', _ => exact absurd (by simp) h3'

/-! ### Dropping the γ guard bits and the public-threshold comparator -/

lemma bval_drop : ∀ (k : ℕ) (bs : List Bool), bval (bs.drop k) = bval bs / 2 ^ k
  | 0, bs => by simp
  | k + 1, [] => by simp
  | k + 1, b :: bs => by
    simp only [List.drop_succ_cons, bval_drop k bs, bval_cons, pow_succ']
    have : b.toNat ≤ 1 := Bool.toNat_le b
    rw [← Nat.div_div_eq_div_mul]
    congr 1
    omega

/-- Full subtractor with a *public* subtrahend bit `t`: `x - t - β = d - 2 β'`.
With `t` public this costs one secure product per bit. -/
def fs (x t β : Bool) : Bool × Bool := (xor (xor x t) β, (!x && (t || β)) || (t && β))

lemma fs_spec (x t β : Bool) :
    x.toNat + 2 * (fs x t β).2.toNat = t.toNat + β.toNat + (fs x t β).1.toNat := by
  cases x <;> cases t <;> cases β <;> decide

/-- Borrow-out of `xs - ts` (equal lengths). -/
def borrow : List Bool → List Bool → Bool → Bool
  | x :: xs, t :: ts, β => borrow xs ts (fs x t β).2
  | _, _, β => β

lemma borrow_spec : ∀ (xs ts : List Bool) (β : Bool), xs.length = ts.length →
    (borrow xs ts β = true ↔ bval xs < bval ts + β.toNat)
  | [], [], β, _ => by cases β <;> simp [borrow]
  | x :: xs, t :: ts, β, h => by
    have ih := borrow_spec xs ts (fs x t β).2 (by simpa using h)
    have hf := fs_spec x t β
    have hd : (fs x t β).1.toNat ≤ 1 := Bool.toNat_le _
    have hx : x.toNat ≤ 1 := Bool.toNat_le _
    have ht : t.toNat ≤ 1 := Bool.toNat_le _
    have hb : β.toNat ≤ 1 := Bool.toNat_le _
    simp only [borrow, bval_cons]
    rw [ih]
    rcases hβ' : (fs x t β).2 with _ | _ <;> simp only [hβ', Bool.toNat_false,
      Bool.toNat_true] at hf ⊢ <;> omega

/-- Comparator against a public threshold: `[τ ≤ value(xs)]`. -/
def geqPub (xs : List Bool) (τ : ℕ) : Bool := !(borrow xs (toBits xs.length τ) false)

theorem geqPub_spec (xs : List Bool) (τ : ℕ) (hτ : τ < 2 ^ xs.length) :
    geqPub xs τ = decide (τ ≤ bval xs) := by
  have := borrow_spec xs (toBits xs.length τ) false (by simp)
  rw [bval_toBits, Nat.mod_eq_of_lt hτ] at this
  unfold geqPub
  by_cases h : τ ≤ bval xs
  · have : borrow xs (toBits xs.length τ) false = false := by
      by_contra hc; simp at hc; have := this.mp hc; simp at this; omega
    simp [this, h]
  · have : borrow xs (toBits xs.length τ) false = true := this.mpr (by simp; omega)
    simp [this, h]

/-! ### Limb placement (shift + pad) for multi-limb recombination -/

/-- Place a limb at bit offset `off` inside a width-`n` vector. -/
def place (n off : ℕ) (bs : List Bool) : List Bool :=
  (List.replicate off false ++ bs ++ List.replicate n false).take n

lemma bval_replicate_false_append (m : ℕ) (bs : List Bool) :
    bval (List.replicate m false ++ bs) = 2 ^ m * bval bs := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, pow_succ]; ring

lemma bval_append_replicate_false (bs : List Bool) (m : ℕ) :
    bval (bs ++ List.replicate m false) = bval bs := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih]

lemma place_spec (n off : ℕ) (bs : List Bool) :
    bval (place n off bs) = (2 ^ off * bval bs) % 2 ^ n ∧ (place n off bs).length = n := by
  constructor
  · unfold place
    rw [bval_take, List.append_assoc, bval_replicate_false_append, bval_append_replicate_false]
  · simp [place]; omega

end PQWOV.Circ
