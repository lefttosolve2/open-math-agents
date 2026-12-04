import OMAReductions.R_oeis_a003313_R1

open OMA.S_oeis_a003313

namespace SmallAdditionChains

private def lower : Array ℕ := #[0, 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 7]

private def good (r n : ℕ) : Bool := decide (31 < n ∨ lower[n]! ≤ r)

private theorem lower_eq : ∀ i : Fin 32, lower[i.val]! = Nat.log 2 i.val + Nat.clog 2 (binaryWeight i.val) := by
  decide +kernel

private theorem lower_le : ∀ i : Fin 32, lower[i.val]! ≤ 7 := by
  decide +kernel

private def choices (xs : List ℕ) : List ℕ :=
  (xs.flatMap (fun a => xs.map (fun b => a+b))).eraseDups

private def checkTree : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, v, _ => good r v
  | t+1, r, v, xs =>
      good r v && (choices xs).all (fun z => checkTree t (r+1) z (z::xs))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem root_checked : checkTree 6 0 1 [1] = true := by
  decide +kernel

private theorem next_mem {x y : ℕ} {xs : List ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    x+y ∈ choices xs := by
  unfold choices
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem follow {n r : ℕ} {c : ℕ → ℕ} (chain : IsAdditionChain n r c) (fuel : ℕ) :
    ∀ (i : ℕ) (xs : List ℕ), checkTree fuel i (c i) xs = true →
    (∀ j ≤ i, c j ∈ xs) → i ≤ r → r ≤ i+fuel → good r n = true := by
  induction fuel with
  | zero =>
    intro i xs ok _ hi hr
    have e : i = r := by omega
    subst i
    simpa [checkTree, chain.2.1] using ok
  | succ t ih =>
    intro i xs ok cover hi hr
    obtain ⟨here, all⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : i = r
    · subst i
      simpa [chain.2.1] using here
    · obtain ⟨j,hj,k,hk,sum⟩ := chain.2.2 (i+1) (by omega) (by omega)
      have member : c (i+1) ∈ choices xs := by
        rw [sum]
        exact next_mem (cover j (by omega)) (cover k (by omega))
      apply ih (i+1) (c (i+1)::xs) (List.all_eq_true.mp all _ member) _ (by omega) (by omega)
      intro q hq
      rcases Nat.eq_or_lt_of_le hq with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (cover q (by omega))

end SmallAdditionChains

theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n _ hn r c chain
  let i : Fin 32 := ⟨n,by omega⟩
  have eq := SmallAdditionChains.lower_eq i
  change SmallAdditionChains.lower[n]! = _ at eq
  rw [← eq]
  by_cases large : 7 ≤ r
  · exact (SmallAdditionChains.lower_le i).trans large
  · have checked : SmallAdditionChains.checkTree 6 0 (c 0) [1] = true := by
      simpa [chain.1] using SmallAdditionChains.root_checked
    have res := SmallAdditionChains.follow chain 6 0 [1] checked
      (by
        intro j hj
        have hj0 : j = 0 := by omega
        simp [hj0, chain.1]) (by omega) (by omega)
    have h := of_decide_eq_true res
    exact h.resolve_left (by omega)
