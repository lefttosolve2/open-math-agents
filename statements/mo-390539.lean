import Mathlib

/-!
# One formula that colours the pairs of [N] properly modulo N - 1 for every even N

Title of the post: 'Coloring finite subsets of a fixed size with a single modular function'.

Source: https://mathoverflow.net/questions/390539

The posing sentences, quoted from the post (TeX as posted):

'A function $f:[N]^k\rightarrow M$ is a coloring function if $f(s_1) = f(s_2)$ implies that $s_1=s_2$ or
$s_1 \cap s_2 = \emptyset $ .'

'When $k=2$ , $M=N-1$ and it is widely known and easily shown that there is a function $f(i,j)$ , such that
for every even $N$ , $f(s)=f(i,j)\bmod (N-1)$ is a coloring function for 2 and N where
$s =\langle i, j \rangle$ , $0 \leq i < j < N$ .'

Reading choices.
* The case k = 2, which the post states as known, is formalized. The post's question (whether a single such
  formula exists for some k > 2) has no stated answer and is not formalized.
* f is one function ℕ → ℕ → ℕ, the same for every N. The pair s = ⟨i, j⟩ with 0 ≤ i < j < N gets the colour
  `f i j % (N - 1)`, a number in {0, ..., N - 2}, so N - 1 colours are used, as M = N - 1 says.
* 'coloring function': two pairs with the same colour are the same pair, or are disjoint as sets {i, j}.
* 'every even N': every even natural number N (for N = 0 there are no pairs).

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_390539

theorem main : ∃ f : ℕ → ℕ → ℕ, ∀ N : ℕ, Even N →
    ∀ i j i' j' : ℕ, i < j → j < N → i' < j' → j' < N →
      f i j % (N - 1) = f i' j' % (N - 1) →
        (i = i' ∧ j = j') ∨ Disjoint ({i, j} : Finset ℕ) {i', j'} := by
  sorry

end OMA.S_mo_390539
