# p_c enclosure for oriented bond percolation on the square lattice

The quantity is the critical probability p_c of oriented bond percolation on the square lattice.
No exact value is known, so the output is a rigorous enclosure with exact rational endpoints.

## Method

The program assembles the two best published bounds and compares them in exact rational
arithmetic (Python `fractions.Fraction`, no floating point anywhere):

* lower end `p_c >= 0.636893 = 636893/1000000`, Couronné (2023), arXiv:2308.11259
  (stochastic domination by multitype Galton-Watson trees);
* upper end `p_c <= 2/3`, Liggett (1995), Ann. Appl. Probab. 5, 613-636, as cited by
  Garet and Marchand (arXiv:1807.05736) and Gomes, Pereira and Sanchis (arXiv:2106.10388).

## Error analysis

There is none to do: both endpoints are exact rationals and both inequalities are theorems
of the cited papers; the program only builds the decimal 0.636893 digit by digit as an exact
Fraction (and checks it equals 636893/1000000), checks `0 <= lo < hi <= 1`, and prints the
interval. The enclosure is therefore exactly `[636893/1000000, 2/3]`; it contains p_c by
transitivity of the two published inequalities. The program certifies a bound on p_c, never
its exact value.
