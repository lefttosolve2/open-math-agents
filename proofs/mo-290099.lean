import OMAStatements.S_mo_290099

open OMA.S_mo_290099
open Filter Topology

namespace OMA.P_mo_290099

variable {d : ℕ} {o : Point d} {ε : ℝ} {x : ℕ → Point d}

theorem mem_seen {n : ℕ} {b : Index d} :
    b ∈ seen o ε x n ↔ ∃ k < n, box o ε (x k) = b := by
  rw [seen, Set.image_image]
  rfl

theorem seen_mono {n m : ℕ} (h : n ≤ m) : seen o ε x n ⊆ seen o ε x m := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := mem_seen.mp hb
  exact mem_seen.mpr ⟨k, hk.trans_le h, rfl⟩

theorem seen_finite (n : ℕ) : (seen o ε x n).Finite :=
  ((Set.finite_Iio n).image x).image _

theorem box_mono (hε : 0 < ε) : Monotone (box o ε) := by
  intro y z hyz i
  exact Int.floor_mono ((div_le_div_iff_of_pos_right hε).2 (sub_le_sub_right (hyz i) _))

theorem bounded_counts (hε : 0 < ε) (A : Set (Point d)) (l u : Point d)
    (hA : A ⊆ Set.Icc l u) (hx : Set.range x ⊆ A) :
    let B := box o ε '' A
    let R := Set.range (box o ε ∘ x)
    B.Finite ∧ R.Finite ∧ Monotone (count o ε x) ∧
    (∀ᶠ n in atTop, seen o ε x n = R ∧ count o ε x n = R.ncard) ∧
    (∀ w : ℕ → ℝ, Tendsto
      (fun n => w n * ((R.ncard : ℝ) - count o ε x n)) atTop (𝓝 0)) ∧
    (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n, 0 ≤ r n) →
      ((∀ᶠ n in atTop, (B.ncard : ℝ) - count o ε x n ≤ r n) ↔
        ∀ y ∈ A, ∃ k, box o ε (x k) = box o ε y)) := by
  intro B R
  have hB : B.Finite := by
    have hgrid : {b : Index d | ∀ i, b i ∈ Set.Icc (box o ε l i) (box o ε u i)}.Finite :=
      Set.Finite.pi' fun _ => Set.finite_Icc _ _
    refine hgrid.subset ?_
    rintro _ ⟨y, hy, rfl⟩ i
    exact ⟨box_mono hε (hA hy).1 i, box_mono hε (hA hy).2 i⟩
  have hRB : R ⊆ B := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, hx ⟨k, rfl⟩, rfl⟩
  have hR := hB.subset hRB
  have hcover : ∀ᶠ n in atTop, ∀ b ∈ R, b ∈ seen o ε x n := by
    refine hR.eventually_all.2 ?_
    rintro _ ⟨k, rfl⟩
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact mem_seen.mpr ⟨k, hn, rfl⟩
  have hstable : ∀ᶠ n in atTop, seen o ε x n = R ∧ count o ε x n = R.ncard := by
    filter_upwards [hcover] with n hn
    have heq : seen o ε x n = R := by
      refine Set.Subset.antisymm ?_ hn
      intro b hb
      obtain ⟨k, _, hk⟩ := mem_seen.mp hb
      exact ⟨k, hk⟩
    exact ⟨heq, congrArg Set.ncard heq⟩
  refine ⟨hB, hR, fun n m h => Set.ncard_le_ncard (seen_mono h) (seen_finite m), hstable, ?_, ?_⟩
  · intro w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hstable] with n hn
    simp [hn.2]
  · intro r hr hrnonneg
    constructor
    · intro hgap y hy
      by_contra h
      have hstrict : R ⊂ B :=
        (Set.ssubset_iff_of_subset hRB).2 ⟨box o ε y, ⟨y, hy, rfl⟩, h⟩
      have hcard : (R.ncard : ℝ) < B.ncard := by
        exact_mod_cast Set.ncard_lt_ncard hstrict hB
      have hsmall := (tendsto_order.1 hr).2 _ (sub_pos.mpr hcard)
      obtain ⟨n, hs, hg, ht⟩ := (hstable.and (hgap.and hsmall)).exists
      rw [hs.2] at hg
      exact (not_lt_of_ge hg) ht
    · intro hall
      have hBR : B ⊆ R := by
        rintro _ ⟨y, hy, rfl⟩
        exact hall y hy
      have heq := Set.Subset.antisymm hRB hBR
      filter_upwards [hstable] with n hn
      simpa only [hn.2, heq, sub_self] using hrnonneg n

theorem orbit_gap (f : Point d → Point d) (a p : Point d) (b : Index d)
    (hf : Continuous f) (hp : f p = p) :
    let x := fun k : ℕ => f^[k] a
    p ∈ closure (Set.range x) →
    p ∉ closure {y | box o ε y = b} →
    (∀ s : ℕ, ∃ k : ℕ, box o ε (x (k + s)) = b) →
    ∀ n : ℕ, ∃ s : ℕ, ∃ m > n,
      count o ε (fun k => x (k + s)) n < count o ε (fun k => x (k + s)) m := by
  intro x hcl hout hhit n
  let U := (closure {y | box o ε y = b})ᶜ
  have hU : U ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hout
  have havoid : ∀ᶠ y in 𝓝 p, ∀ k ∈ Set.Iio n, f^[k] y ∈ U := by
    refine (Set.finite_Iio n).eventually_all.2 ?_
    intro k _
    have ht := (hf.iterate k).continuousAt (x := p)
    rw [ContinuousAt, Function.iterate_fixed hp k] at ht
    exact ht hU
  obtain ⟨_, hy, s, rfl⟩ := (mem_closure_iff_nhds.1 hcl) _ havoid
  obtain ⟨k, hk⟩ := hhit s
  have hb : b ∉ seen o ε (fun j => x (j + s)) n := by
    intro hb
    obtain ⟨j, hj, hjb⟩ := mem_seen.mp hb
    have hmem : f^[j] (x s) ∈ U := hy j hj
    apply hmem
    rw [← Function.iterate_add_apply]
    exact subset_closure hjb
  let m := max (n + 1) (k + 1)
  have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hkm : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
  refine ⟨s, m, hnm, Set.ncard_lt_ncard ?_ (seen_finite m)⟩
  exact (Set.ssubset_iff_of_subset (seen_mono hnm.le)).2 ⟨b, mem_seen.mpr ⟨k, hkm, hk⟩, hb⟩

end OMA.P_mo_290099

open OMA.P_mo_290099

theorem OMA.solution : type_of% @OMA.S_mo_290099.main := by
  intro d o ε hε
  refine ⟨?_, fun A l u hA x hx => bounded_counts hε A l u hA hx, orbit_gap⟩
  intro y b
  rw [funext_iff]
  simp only [box, Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε,
    le_sub_iff_add_le, sub_lt_iff_lt_add]
  simp only [add_comm]
