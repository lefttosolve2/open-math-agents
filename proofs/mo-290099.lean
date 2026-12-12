import OMAStatements.S_mo_290099
import Mathlib
-- Credit: @pankajarm
open Filter Topology

namespace OMA.X180w1A
open OMA.S_mo_290099

theorem box_iff' {d : ℕ} (o : Point d) {ε : ℝ} (hε : 0 < ε) (y : Point d) (b : Index d) :
    box o ε y = b ↔
      ∀ i, o i + b i * ε ≤ y i ∧ y i < o i + ((b i : ℝ) + 1) * ε := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [box, Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem seen_finite {d : ℕ} (o : Point d) (ε : ℝ) (x : ℕ → Point d) (n : ℕ) :
    (seen o ε x n).Finite :=
  ((Set.finite_Iio n).image x).image _

theorem seen_mono {d : ℕ} (o : Point d) (ε : ℝ) (x : ℕ → Point d) {n m : ℕ} (h : n ≤ m) :
    seen o ε x n ⊆ seen o ε x m :=
  Set.image_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem seen_sub {d : ℕ} (o : Point d) (ε : ℝ) (x : ℕ → Point d) (n : ℕ) :
    seen o ε x n ⊆ Set.range (box o ε ∘ x) := by
  rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩
  exact ⟨j, rfl⟩

theorem boxes_finite {d : ℕ} (o : Point d) {ε : ℝ} (hε : 0 < ε) (A : Set (Point d))
    (l u : Point d) (hA : A ⊆ Set.Icc l u) : (box o ε '' A).Finite := by
  have hfin : (Set.pi Set.univ
      (fun i => Set.Icc ⌊(l i - o i) / ε⌋ ⌊(u i - o i) / ε⌋)).Finite :=
    Set.Finite.pi fun i => Set.finite_Icc _ _
  refine hfin.subset ?_
  rintro _ ⟨y, hy, rfl⟩ i -
  have h := hA hy
  constructor
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [h.1 i]) hε.le)
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [h.2 i]) hε.le)

theorem eventually_seen {d : ℕ} (o : Point d) (ε : ℝ) (x : ℕ → Point d)
    (hR : (Set.range (box o ε ∘ x)).Finite) :
    ∀ᶠ n in atTop, seen o ε x n = Set.range (box o ε ∘ x) := by
  have h : ∀ᶠ n in atTop, ∀ r ∈ Set.range (box o ε ∘ x), r ∈ seen o ε x n := by
    rw [Filter.eventually_all_finite hR]
    rintro _ ⟨k, rfl⟩
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    exact ⟨x k, ⟨k, hn, rfl⟩, rfl⟩
  filter_upwards [h] with n hn
  exact Set.Subset.antisymm (seen_sub o ε x n) hn

theorem part3 {d : ℕ} (o : Point d) (ε : ℝ) (f : Point d → Point d) (a p : Point d)
    (b : Index d) (hf : Continuous f) (hp : f p = p)
    (hpcl : p ∈ closure (Set.range (fun k : ℕ => f^[k] a)))
    (hpb : p ∉ closure {y | box o ε y = b})
    (hvis : ∀ s : ℕ, ∃ k : ℕ, box o ε (f^[k + s] a) = b) (n : ℕ) :
    ∃ s : ℕ, ∃ m > n,
      count o ε (fun k => f^[k + s] a) n < count o ε (fun k => f^[k + s] a) m := by
  set U := (closure {y | box o ε y = b})ᶜ with hU
  have hUo : IsOpen U := isClosed_closure.isOpen_compl
  set V := ⋂ k ∈ Finset.range n, (f^[k]) ⁻¹' U with hV
  have hVo : IsOpen V :=
    isOpen_biInter_finset fun k _ => hUo.preimage (hf.iterate k)
  have hpV : p ∈ V := by
    simp only [hV, Set.mem_iInter, Set.mem_preimage]
    intro k _
    rw [Function.iterate_fixed hp k]
    exact hpb
  obtain ⟨_, hyV, ⟨s, rfl⟩⟩ := mem_closure_iff.1 hpcl V hVo hpV
  have hnot : ∀ k < n, box o ε (f^[k + s] a) ≠ b := by
    intro k hk hb
    have h1 : f^[k + s] a ∈ U := by
      rw [Function.iterate_add_apply]
      simp only [hV, Set.mem_iInter, Set.mem_preimage] at hyV
      exact hyV k (Finset.mem_range.2 hk)
    exact h1 (subset_closure hb)
  obtain ⟨k, hk⟩ := hvis s
  have hkn : n ≤ k := by
    by_contra h
    exact hnot k (by omega) hk
  refine ⟨s, k + 1, by omega, ?_⟩
  apply Set.ncard_lt_ncard _ (seen_finite _ _ _ _)
  rw [Set.ssubset_iff_of_subset (seen_mono _ _ _ (by omega))]
  refine ⟨b, ⟨_, ⟨k, by simp, rfl⟩, hk⟩, ?_⟩
  rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
  exact hnot j hj h

end OMA.X180w1A

open OMA.X180w1A OMA.S_mo_290099 in
theorem OMA.solution : type_of% @OMA.S_mo_290099.main := by
  intro d o ε hε
  refine ⟨fun y b => box_iff' o hε y b, ?_, ?_⟩
  · intro A l u hA x hx B R
    have hRB : R ⊆ B := by
      rintro _ ⟨k, rfl⟩
      exact ⟨x k, hx ⟨k, rfl⟩, rfl⟩
    have hB : B.Finite := boxes_finite o hε A l u hA
    have hR : R.Finite := hB.subset hRB
    have hev := eventually_seen o ε x hR
    have hev2 : ∀ᶠ n in atTop, OMA.S_mo_290099.count o ε x n = R.ncard := by
      filter_upwards [hev] with n hn
      exact congrArg Set.ncard hn
    refine ⟨hB, hR, ?_, ?_, ?_, ?_⟩
    · intro n m hnm
      exact Set.ncard_le_ncard (seen_mono o ε x hnm) (seen_finite _ _ _ _)
    · filter_upwards [hev] with n hn
      exact ⟨hn, congrArg Set.ncard hn⟩
    · intro w
      apply tendsto_const_nhds.congr'
      filter_upwards [hev2] with n hn
      simp [hn]
    · intro r hr hr0
      constructor
      · intro h
        have h' : ∀ᶠ n in atTop, (B.ncard : ℝ) - R.ncard ≤ r n := by
          filter_upwards [h, hev2] with n hn hn2
          rwa [hn2] at hn
        have hle := ge_of_tendsto hr h'
        have hle2 : B.ncard ≤ R.ncard := by
          have : (B.ncard : ℝ) ≤ R.ncard := by linarith
          exact_mod_cast this
        have hEq : R = B := Set.eq_of_subset_of_ncard_le hRB hle2 hB
        intro y hy
        have : box o ε y ∈ R := hEq ▸ ⟨y, hy, rfl⟩
        obtain ⟨k, hk⟩ := this
        exact ⟨k, hk⟩
      · intro h
        have hEq : R = B := by
          refine Set.Subset.antisymm hRB ?_
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨k, hk⟩ := h y hy
          exact ⟨k, hk⟩
        filter_upwards [hev2, Filter.Eventually.of_forall hr0] with n hn hn0
        rw [hn, hEq]
        simpa using hn0
  · intro f a p b hf hp x hpcl hpb hvis n
    exact part3 o ε f a p b hf hp hpcl hpb hvis n
