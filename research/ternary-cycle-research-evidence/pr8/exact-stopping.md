# Exact stopping times for expanding ternary runs

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Write $x=n+1$ for a positive seed $n$. An expanding step is $3x'=4x+7e$, where $e=0$ for $x\equiv0\pmod3$ and $e=1$ for $x\equiv2\pmod3$. The expanding run stops when $x\equiv1\pmod3$. On the class $x\equiv0\pmod7$, dividing by seven gives the Dubickas–Mossinghoff $4/3$ map. [Prior work](https://doi.org/10.1090/S0025-5718-09-02211-X) · [Exact scaling and paired ceiling maps](ternary-paired-ceiling-2026-12-10.md)

## Exact stopping family

For every $k\ge1$ and every $c\in\{0,\ldots,6\}$, take $u$ satisfying $u\equiv1\pmod3$ and $3^k u\equiv c\pmod7$. Such a positive $u$ exists by the Chinese remainder theorem and can be chosen between 1 and 21. Set $x_0=3^k u$. Then $x_t=4^t3^{k-t}u$ for $0\le t\le k$. For $t<k$, the state is divisible by three and the zero-correction expanding branch applies. At time $k$, the state is $4^k u\equiv1\pmod3$, so the run stops exactly then. In class zero, $u=7$ gives $z_0=3^k$ for the $4/3$ map, the example already recorded by Dubickas and Mossinghoff. The construction specifies exact stopping times separately in all seven classes.

## Real normalization attempt

Suppose a positive $4/3$ seed survives, so $3z_{t+1}=4z_t+e_t$ with $e_t\in\{0,1\}$. With $\beta=4/3$, the normalized limit is
$$
A=z_0+\frac14\sum_{j\ge0}\beta^{-j}e_j,
\qquad
A\beta^t-z_t=\frac14\sum_{j\ge0}\beta^{-j}e_{t+j}.
$$
Each remainder lies in $[0,1]$. The upper endpoint would force a constant tail of ones. The lower endpoint would force a constant tail of zeros. Either tail contradicts the divisibility required by a positive ordinary integer orbit, as in the earlier repeated-block proof. Thus $z_t=\lfloor A\beta^t\rfloor$, and $\{A\beta^t/3\}$ must avoid $[1/3,2/3)$ at every time. The obstruction is to prove a visit to that interval for the particular real $A$ determined by an ordinary integer seed. The representation alone does not force a visit. This is related to the fractional-part approach in the cited paper. No pointwise proof of universal termination was obtained.

## Finite audit

The exact C++ audit ran in Codespaces for all original seeds $1\le n\le10{,}000{,}000$. It stopped at the first $x\equiv1\pmod3$ and guards against overflow and a 1,000-step implementation limit. Neither guard was reached. The results concern the first expanding run.

| Class of $n+1$ modulo 7 | Seeds | Maximum expanding steps | First seed attaining maximum |
| --- | ---: | ---: | ---: |
| 0 | 1,428,571 | 39 | 3,442,109 |
| 1 | 1,428,571 | 34 | 2,436,049 |
| 2 | 1,428,572 | 41 | 5,650,394 |
| 3 | 1,428,572 | 34 | 6,387,229 |
| 4 | 1,428,572 | 33 | 8,516,308 |
| 5 | 1,428,571 | 40 | 7,533,859 |
| 6 | 1,428,571 | 36 | 9,647,825 |

Reproduce in Codespaces with `c++ -std=c++17 -O2 -Wall -Wextra -Werror ternary-expanding-audit.cpp -o /tmp/ternary-expanding-audit` and run `/tmp/ternary-expanding-audit`. For the exact stopping family run `lean TernaryExactStopping.lean` with Lean 4.33.1. The Codespaces run printed `[propext, Quot.sound]` as the dependencies of `exact_stopping_in_each_class`. The real normalization is a paper derivation, and the table is computational evidence.
