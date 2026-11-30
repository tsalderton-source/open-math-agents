# Cyclotomic prime witnesses for bases 1 through 100

The target is the first child of Left to Solve reduction OeisA117545.conjecture.R1.H1.R1 (pull request 115420). For every integer base n from 1 through 100, the table gives an index k from 1 through 400 for which the absolute value of the cyclotomic polynomial Phi_k evaluated at n is prime.

Run `python3 verify.py` to verify the 100 polynomial evaluations and all recursive primality certificates using only Python's standard library. Each certificate follows Pocklington's theorem. The first branch of the reduction covers precisely these 100 bases. The original infinite conjecture also includes larger bases.

`OeisA117545.conjecture.R1.H1.R1.H1.lean` is the proof candidate for the project checker. The polynomial expressions use the divisor-product identity, and the file verifies its large primes with modular arithmetic. The modular-exponentiation and Pocklington lemmas are adapted from the project's pull request 64709. The Lean file has not yet been checked with the project's pinned kernel.
