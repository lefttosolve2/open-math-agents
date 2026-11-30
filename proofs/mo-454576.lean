import OMAStatements.S_mo_454576

/-! Source: tony, MathOverflow 454576, https://mathoverflow.net/q/454576. Formalization: @AndrewG179. -/
namespace MO454576
private lemma twice_choose_two (x : ℕ) : 2 * x.choose 2 + x = x^2 := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

theorem twoColorFiber (m t : ℕ) :
    ((Finset.range (m+1)).filter (fun h => h.choose 2 + (m-h).choose 2 = t)).card ≤ 2 := by
  let F := (Finset.range (m+1)).filter (fun h => h.choose 2 + (m-h).choose 2 = t)
  change F.card ≤ 2
  by_cases hn : F.Nonempty
  · obtain ⟨h,hh⟩ := hn
    have eqn (j : ℕ) (hj : j ∈ F) : (j:ℤ)^2 + ((m:ℤ)-j)^2 = 2*(t:ℤ)+m := by
      obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
      have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj1
      have he : j^2+(m-j)^2 = 2*t + m := by
        have e1 := twice_choose_two j
        have e2 := twice_choose_two (m-j)
        have e3 : m-j+j=m := Nat.sub_add_cancel hjm
        omega
      simpa only [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) he
    have hs : F ⊆ {h,m-h} := by
      intro j hj
      have hz : ((j:ℤ)-h)*((j:ℤ)+h-m)=0 := by nlinarith only [eqn j hj,eqn h hh]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases mul_eq_zero.mp hz with h1|h2
      · left; omega
      · right; omega
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hn]
theorem twoColorWeight (m t : ℕ) :
    (∑ k ∈ (Finset.range (m+1)).filter (fun h => h.choose 2 + (m-h).choose 2 = t), m.choose k) ≤
      2 * m.choose (m/2) := by
  let F := (Finset.range (m+1)).filter (fun h => h.choose 2 + (m-h).choose 2 = t)
  change ∑ k ∈ F, m.choose k ≤ _
  calc
    _ ≤ ∑ _k ∈ F, m.choose (m/2) := Finset.sum_le_sum (fun k _ => Nat.choose_le_middle k m)
    _ = F.card * m.choose (m/2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (twoColorFiber m t)
end MO454576
namespace OMA.S_mo_454576
open Finset

private theorem slice (m d N : ℕ) :
    (univ.filter (fun s : Finset (Fin m) => d + s.card.choose 2 + (m-s.card).choose 2 = N)).card ≤ 2*m.choose (m/2) := by
  classical
  let F := (range (m+1)).filter (fun k => k.choose 2 + (m-k).choose 2 = N-d)
  let G := fun k => (univ : Finset (Fin m)).powersetCard k
  have inc : (univ.filter (fun s : Finset (Fin m) => d + s.card.choose 2 + (m-s.card).choose 2 = N)) ⊆ F.biUnion G := by
    intro s hs
    have h := (mem_filter.mp hs).2
    apply mem_biUnion.mpr
    refine ⟨s.card, mem_filter.mpr ⟨mem_range.mpr ?_, by omega⟩, ?_⟩
    · have hu := Finset.card_le_univ s
      simpa using Nat.lt_succ_of_le hu
    · exact mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  calc
    _ ≤ (F.biUnion G).card := card_le_card inc
    _ ≤ ∑ k ∈ F, (G k).card := card_biUnion_le
    _ = ∑ k ∈ F, m.choose k := by simp [G]
    _ ≤ _ := MO454576.twoColorWeight m (N-d)

theorem bound (n L N : ℕ) : assignmentCount n L N ≤
    ∑ m ∈ range (n+1), n.choose m * (L^(n-m) * (2*m.choose (m/2))) := by
  classical
  unfold assignmentCount
  apply sum_le_sum
  intro m _
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _w : Fin (n-m) → Fin L, 2*m.choose (m/2) :=
      sum_le_sum (fun w _ => slice m (otherPairs w) N)
    _ = _ := by simp
end OMA.S_mo_454576

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := OMA.S_mo_454576.bound
