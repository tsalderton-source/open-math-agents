"""Verify every integer witness and Pocklington certificate using stock Python."""
import json
import math
from functools import lru_cache
from pathlib import Path

base = Path(__file__).resolve().parent
rows = json.loads((base / 'witnesses.json').read_text())
certs = json.loads((base / 'certificates.json').read_text())

@lru_cache(maxsize=None)
def check_prime(p):
    assert p >= 2
    if p <= 10**6:
        return all(p % d for d in range(2, math.isqrt(p)+1))
    a, factors = certs[str(p)]
    assert all(q < p and e > 0 and check_prime(q) for q,e in factors)
    assert len({q for q,e in factors}) == len(factors)
    F = math.prod(q**e for q,e in factors)
    assert (p-1)%F == 0 and F*F > p and pow(a,p-1,p)==1
    for q,e in factors:
        r = pow(a,(p-1)//q,p)
        assert r > 1 and math.gcd(r-1,p)==1
    return True

@lru_cache(maxsize=None)
def phi_at(k,n):
    if n==1:
        assert k==2
        return 2  # Phi_2(X) = X + 1.
    divisor_product = math.prod(phi_at(d,n) for d in range(1,k) if not k%d)
    value,rem = divmod(n**k-1,divisor_product)
    assert not rem
    return value

assert [r[0] for r in rows] == list(range(1,101))
for n,k,ps in rows:
    p = int(ps)
    assert 1<=k<=400 and abs(phi_at(k,n))==p and check_prime(p)
print(f'Verified {len(rows)} cyclotomic witnesses and {len(certs)} recursive Pocklington certificates.')
