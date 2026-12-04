import Mathlib
import OMAStatements.S_mo_448440



/-!

Source: https://mathoverflow.net/questions/448440 (Mahtab, 8 June 2023).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question:

> A finitely generated group `G` is called limit group if, for any finite subset `S ⊂ G`,
> there exists a homomorphism `f : G → F` (where `F` is a free group of finite rank) so that
> the restriction of `f` to `S` is injective.
>
> Let `H` be a proper retract of `G`, i.e., a subgroup `H ⪇ G` for which there exists a
> homomorphism `r : G → H` such that `r(h) = h` for all `h ∈ H`.
>
> By Louder's theorem, there is a function `D(n)` such that if `F_n → L_1 → ⋯ → L_k` is a
> sequence of proper epimorphisms of limit groups, where `F_n` is a free group with `n`
> generators, then `k ≤ D(n)`. Let `G` be a limit group. In particular, take `L_1` equal to
> `G` [...]; then there exists an integer `k_G` such that for every sequence with proper
> retractions `G = L_1 → G_2 → ⋯ → G_k`, we have `k ≤ k_G`. If `H` is a proper retract of a
> limit group `G`, then is `k_H ⪇ k_G`?

How every notion is read:

* *Limit group* (`IsLimitGroup`): `G` is finitely generated and for every finite subset `S`
  there are `n` and a homomorphism `G →* FreeGroup (Fin n)` that is injective on `S`.
* *Proper retract* (`IsProperRetract K L`): for subgroups `K, L` of the ambient group, `K` is
  a proper subgroup of `L` and there is a homomorphism `r : L →* K` with `r k = k` for all
  `k ∈ K`.
* *Sequence of proper retractions* of length `k` starting at `L_1`: subgroups
  `L_1 > L_2 > ⋯ > L_k`, each a proper retract of the previous one. Every group in such a
  sequence embeds in `L_1` (by composing the inclusions), so all of them are written as
  subgroups of the ambient group `G`; a sequence starting at the subgroup `H` is then exactly a
  sequence for `H` as a group in its own right. The sequence is recorded by `L : ℕ → Subgroup G`
  with `L 0 = L_1`; only the entries `L 0, …, L (k - 1)` matter. The trivial sequence `L_1`
  alone has length `k = 1`.
* *`k_G`*: as the source states it, `k_G` is only *some* upper bound on these lengths, which
  does not determine it (any larger integer also works, as the MathOverflow comments point
  out). Following the comments (YCor, HJRW), `k_G` is read as the *largest* length of such a
  sequence: `retractChainLength ⊤ = sSup (retractChainLengths ⊤)`, and `k_H` is the same
  quantity for the subgroup `H`.
* Finiteness of `k_G`: this is what the source derives from Louder's theorem (finite length of
  chains of proper epimorphisms of limit groups starting at a given finitely generated free
  group). Louder's theorem is not available in Mathlib, so it enters as the hypothesis
  `BddAbove (retractChainLengths (⊤ : Subgroup G))`. Finiteness of `k_H` is not assumed.

The statement: for a limit group `G` whose retraction chain lengths are bounded (Louder) and a
proper retract `H` of `G` (a proper subgroup `H` with a homomorphism `r : G →* H` fixing `H`
pointwise), `k_H < k_G`.
-/
namespace OMA.S_mo_448440

/-- If `H` is a proper retract of a limit group `G` (whose retraction chain lengths are bounded,
by Louder's theorem), then `k_H < k_G`. -/
theorem solution_proof : ∀ (G : Type) [Group G], IsLimitGroup G →
    BddAbove (retractChainLengths (⊤ : Subgroup G)) →
    ∀ (H : Subgroup G), H < ⊤ → ∀ (r : G →* H), (∀ h : H, r h = h) →
      retractChainLength H < retractChainLength (⊤ : Subgroup G) := by
  intro G _ _ hB H hH r hr
  have step : ∀ k ∈ retractChainLengths H,
      k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    intro k hk
    rcases hk with ⟨hk, L, hL, hstep⟩
    refine ⟨by omega, (fun n => Nat.casesOn n ⊤ L), rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change IsProperRetract (L 0) ⊤
      rw [hL]
      exact ⟨hH, r.comp (Subgroup.subtype ⊤), fun x => hr x⟩
    | succ i =>
      change IsProperRetract (L (i + 1)) (L i)
      exact hstep i (by omega)
  have hBH : BddAbove (retractChainLengths H) := by
    rcases hB with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro k hk
    have h : k + 1 ≤ B := hB (step k hk)
    omega
  have hne : (retractChainLengths H).Nonempty := by
    refine ⟨1, le_rfl, (fun _ => H), rfl, ?_⟩
    intro i hi
    omega
  change sSup (retractChainLengths H) < sSup (retractChainLengths (⊤ : Subgroup G))
  exact le_csSup hB (step _ (Nat.sSup_mem hne hBH))

end OMA.S_mo_448440

open OMA.S_mo_448440 in
theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  exact solution_proof
