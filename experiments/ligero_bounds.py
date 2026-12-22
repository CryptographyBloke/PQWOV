import math

P_LOG = math.log2(2**64 - 2**32 + 1)


def ligero_rbr(k, ell, t, ext):
    n = 4 * k
    e = (n - k) // 4 - 1
    field = math.log2(e + 9) - ext * P_LOG
    q1 = (1 - e / n) ** t
    q2 = 5 * ((e + 2 * k) / n) ** t
    query = math.log2(q1 + q2) if q1 + q2 > 0 else -1e9
    return max(field, query), field, query
