// SPDX-License-Identifier: MIT
// PQ-WOV T004 (spec §23): minimal on-chain anchor for a sealed board and a decision claim.
// Stores commitments only (64-byte SHA-512 digests split into two words). Verification modes:
//   * public verifiability  — anyone fetches the content-addressed data and runs the auditor
//                             (prototype/src/sealed_board.rs::audit); the contract only fixes what
//                             is being verified;
//   * trusted attestation   — the claim counts as accepted once k of the registered auditors attest;
//   * contract-enforced verification — NOT provided: ~1.4 MB of Ligero proof per ballot (calldata
//                             alone ≈ 22M gas per ballot) exceeds on-chain budgets.
// Compiled with solc 0.8.26 (experiments/T004/compile_contract.py); not deployed.
pragma solidity ^0.8.26;

contract SealedBoard {
    struct D64 { bytes32 hi; bytes32 lo; }

    address public immutable publisher;
    D64 public ctxDigest;          // poll id, snapshot root, tau, pk hash, params hash, capacity
    D64 public seal;               // H(ctx ‖ count ‖ acc)
    uint64 public ballotCount;
    bool public sealed_;
    bool public claimed;
    bool public decision;
    D64 public transcriptHash;
    uint8 public immutable k;
    mapping(address => bool) public isAuditor;
    mapping(address => bool) public attested;
    uint8 public attestations;

    event Sealed(bytes32 hi, bytes32 lo, uint64 count);
    event Claimed(bool decision, bytes32 thi, bytes32 tlo);
    event Attested(address auditor, uint8 total);

    constructor(D64 memory ctx_, address[] memory auditors, uint8 k_) {
        require(k_ > 0 && k_ <= auditors.length, "bad k");
        publisher = msg.sender;
        ctxDigest = ctx_;
        k = k_;
        for (uint256 i = 0; i < auditors.length; i++) {
            isAuditor[auditors[i]] = true;
        }
    }

    function postSeal(D64 calldata s, uint64 count) external {
        require(msg.sender == publisher, "only publisher");
        require(!sealed_, "write-once");
        seal = s;
        ballotCount = count;
        sealed_ = true;
        emit Sealed(s.hi, s.lo, count);
    }

    // Publisher-only (T004 self-review): with an open postClaim anyone could front-run the
    // write-once claim with a wrong decision and block the honest claim forever (liveness attack;
    // a wrong claim still never reaches k attestations while fewer than k auditors are corrupt).
    // The publisher is already liveness-critical (it alone seals), so this adds no new trust.
    function postClaim(bool b, D64 calldata t) external {
        require(msg.sender == publisher, "only publisher");
        require(sealed_, "not sealed");
        require(!claimed, "write-once");
        decision = b;
        transcriptHash = t;
        claimed = true;
        emit Claimed(b, t.hi, t.lo);
    }

    function attest() external {
        require(claimed, "no claim");
        require(isAuditor[msg.sender], "not an auditor");
        require(!attested[msg.sender], "already attested");
        attested[msg.sender] = true;
        attestations += 1;
        emit Attested(msg.sender, attestations);
    }

    function acceptedByAttestation() external view returns (bool) {
        return claimed && attestations >= k;
    }
}
