import Mathlib

/-!
# Some Orbits of Free Words that are Determined by Measures on Finite Groups

Source: https://arxiv.org/abs/1908.03801
  (L. Hanany, C. Meiri, D. Puder, J. Algebra 555 (2020), 305--324)

Credit: @synrize

The source fixes an integer `r >= 1` and writes `F = F_r` for the free group on the generators
`x_1, ..., x_r`.  Every word `w` in `F` induces the word map `G^r -> G` on every finite group `G`,
given by substituting the generator `x_i` by the `i`-th element of `G^r`.  The push-forward of the
uniform measure on `G^r` under this map is the `w`-measure on `G`.

Conjecture 1.2 of the source: if two words `w1 w2 : F_r` induce the same measure on every finite
group, then they lie in the same `Aut F_r`-orbit, that is, there is an automorphism `theta` of
`F_r` with `theta w1 = w2`.  (The source also states Fact 1.1, that automorphic words always do
induce the same measure; the conjecture is the converse.)

The `w`-measure is encoded below as the pushforward, under the word map, of the uniform
probability mass function on the finite type `Fin r -> G`; this is the same as the pushforward of
the uniform measure.  A word is an element of the free group, so generators are `FreeGroup.of i`
for `i : Fin r`, and substitution is `FreeGroup.lift`.
-/

namespace OMA.S_arxiv_1908_03801

/-- The `w`-measure on the finite group `G`: the pushforward of the uniform measure on `G^r`
along the word map of `w`, which substitutes the `i`-th generator by the `i`-th group element. -/
noncomputable def wordMeasure (r : ℕ) (G : Type*) [Group G] [Fintype G]
    (w : FreeGroup (Fin r)) : PMF G :=
  PMF.map (fun g : Fin r → G => (FreeGroup.lift (fun i => g i)) w)
    (PMF.uniformOfFintype (Fin r → G))

/-- Conjecture 1.2 (Hanany--Meiri--Puder): for `r >= 1`, two words of the free group of rank `r`
which induce the same measure on every finite group lie in the same orbit under `Aut F_r`. -/
theorem main :
    ∀ (r : ℕ), 1 ≤ r → ∀ (w1 w2 : FreeGroup (Fin r)),
      (∀ (G : Type) [Group G] [Fintype G], wordMeasure r G w1 = wordMeasure r G w2) →
      ∃ θ : MulAut (FreeGroup (Fin r)), θ w1 = w2 := by
  sorry

end OMA.S_arxiv_1908_03801
