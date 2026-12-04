import OMAStatements.S_mo_330703
namespace OMA.X_mo_330703
open OMA.S_mo_330703

theorem key {m n : ℕ} (Y : Fin m → V n →L[ℝ] ℝ) (z p : V n)
    (hp : ∀ i, 0 ≤ Y i p) (hvar : ∀ w : V n, (∀ i, 0 ≤ Y i w) → inner ℝ (z - p) (w - p) ≤ 0)
    (x : V n) (hx : ∀ i, Y i p = 0 → Y i x = 0) : inner ℝ (z - p) (x - p) ≤ 0 := by
  have hev : ∀ᶠ t in nhds (0:ℝ), ∀ i, 0 < Y i p → 0 < Y i p + t * (Y i x - Y i p) := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : 0 < Y i p
    · have hc : Continuous (fun t : ℝ => Y i p + t * (Y i x - Y i p)) := by fun_prop
      have ht := hc.tendsto 0
      simp only [zero_mul, add_zero] at ht
      filter_upwards [ht.eventually_const_lt h] with t ht' using fun _ => ht'
    · exact Filter.Eventually.of_forall (fun t h' => absurd h' h)
  obtain ⟨t, ht1, ht2⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  have hw : ∀ i, 0 ≤ Y i (p + t • (x - p)) := by
    intro i
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    rcases (hp i).lt_or_eq with h | h
    · exact (ht1 i h).le
    · rw [← h, hx i h.symm]; simp
  have := hvar _ hw
  rw [add_sub_cancel_left, inner_smul_right] at this
  have ht : (0:ℝ) < t := ht2
  by_contra hc
  push Not at hc
  nlinarith

end OMA.X_mo_330703

open OMA.X_mo_330703 in
theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  intro m n Y z
  set C : Set (OMA.S_mo_330703.V n) := {x | ∀ i, 0 ≤ Y i x} with hC
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb _ i
    simp only [map_add, map_smul, smul_eq_mul]
    have := hx i; have := hy i
    positivity
  have hclosed : IsClosed C := by
    rw [hC, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (Y i).continuous
  obtain ⟨p, hpC, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, fun i => by simp⟩
    hclosed.isComplete hconv z
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconv hpC).mp hpmin
  refine ⟨Finset.univ.filter (fun i => Y i p = 0), ?_⟩
  have hcand : OMA.S_mo_330703.candidate Y z (Finset.univ.filter (fun i => Y i p = 0)) = p := by
    unfold OMA.S_mo_330703.candidate
    have hmem : ∀ x : OMA.S_mo_330703.V n,
        x ∈ (⨅ i : (Finset.univ.filter (fun i => Y i p = 0) : Finset (Fin m)), (Y i).ker) ↔
          ∀ i, Y i p = 0 → Y i x = 0 := by
      intro x
      simp [Submodule.mem_iInf]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [hmem]; exact fun i h => h
    · intro w hw
      rw [hmem] at hw
      have h1 := key Y z p hpC hvar (p + w) (fun i h => by rw [map_add, h, hw i h, add_zero])
      have h2 := key Y z p hpC hvar (p - w) (fun i h => by rw [map_sub, h, hw i h, sub_zero])
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel_left, inner_neg_right] at h2
      linarith
  rw [hcand]
  refine ⟨hpC, fun x hx => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hpmin]
  exact ciInf_le ⟨0, fun _ ⟨w, hw⟩ => hw ▸ norm_nonneg _⟩ (⟨x, hx⟩ : C)
