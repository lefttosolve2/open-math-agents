import OMAStatements.S_mo_349626

namespace OMA.TangentDisks349626

open OMA.S_mo_349626 Set

def radius (n : ℕ) : ℝ := (n : ℝ) + 1

def diskUnion : Set (ℝ × ℝ) := ⋃ n, circleDisk (radius n) (radius n)

lemma disk_mem_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ circleDisk (radius n) (radius n) ↔
      p.1 ^ 2 + p.2 ^ 2 ≤ 2 * radius n * p.1 := by
  change (p.1 - radius n) ^ 2 + p.2 ^ 2 ≤ (radius n) ^ 2 ↔ _
  constructor <;> intro h <;> nlinarith only [h]

lemma disks_nested (n : ℕ) :
    circleDisk (radius n) (radius n) ⊆ circleDisk (radius (n + 1)) (radius (n + 1)) := by
  intro p hp
  have hp' := (disk_mem_iff n p).mp hp
  have hnonneg : 0 ≤ 2 * radius n * p.1 :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans hp'
  have hx := nonneg_of_mul_nonneg_right hnonneg (by unfold radius; positivity)
  apply (disk_mem_iff (n + 1) p).mpr
  calc
    p.1 ^ 2 + p.2 ^ 2 ≤ 2 * radius n * p.1 := hp'
    _ ≤ 2 * radius (n + 1) * p.1 := by
      simp only [radius, Nat.cast_add, Nat.cast_one]
      nlinarith only [hx]

lemma mem_of_fst_pos (p : ℝ × ℝ) (hp : 0 < p.1) : p ∈ diskUnion := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((p.1 ^ 2 + p.2 ^ 2) / (2 * p.1))
  refine mem_iUnion.mpr ⟨n, (disk_mem_iff n p).mpr ?_⟩
  have hn' := (div_lt_iff₀ (by positivity : 0 < 2 * p.1)).mp hn
  unfold radius
  nlinarith only [hn', hp]

lemma axis_not_mem {y : ℝ} (hy : 0 < y) : ((0 : ℝ), y) ∉ diskUnion := by
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  have hn' := (disk_mem_iff n (0, y)).mp hn
  norm_num at hn'
  exact hy.ne' hn'

lemma not_weaklyLocallyCompact :
    ¬ WeaklyLocallyCompactSpace {p : ℝ × ℝ // p ∈ diskUnion} := by
  intro hlocal
  let origin : {p : ℝ × ℝ // p ∈ diskUnion} :=
    ⟨(0, 0), mem_iUnion.mpr ⟨0, by norm_num [disk_mem_iff]⟩⟩
  obtain ⟨K, hK, hKn⟩ :=
    @WeaklyLocallyCompactSpace.exists_compact_mem_nhds _ _ hlocal origin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKn
  have hclosed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hlim : (0, ε / 2) ∈ closure (Subtype.val '' K) := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    let x := min ε δ / 2
    have hx : 0 < x := half_pos (lt_min hε hδ)
    have hxε : x < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
    have hxδ : x < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
    let p : {p : ℝ × ℝ // p ∈ diskUnion} := ⟨(x, ε / 2), mem_of_fst_pos _ hx⟩
    have hpball : p ∈ Metric.ball origin ε := by
      change dist (x, ε / 2) ((0 : ℝ), (0 : ℝ)) < ε
      rw [Prod.dist_eq, max_lt_iff]
      change dist x 0 < ε ∧ dist (ε / 2) 0 < ε
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hx, abs_of_pos (half_pos hε)] using
        And.intro hxε (half_lt_self hε)
    refine ⟨(x, ε / 2), ⟨p, hball hpball, rfl⟩, ?_⟩
    rw [dist_prod_same_right, dist_comm, Real.dist_eq, sub_zero, abs_of_pos hx]
    exact hxδ
  rw [hclosed.closure_eq] at hlim
  obtain ⟨p, _, hp⟩ := hlim
  exact axis_not_mem (half_pos hε) (hp ▸ p.property)

end OMA.TangentDisks349626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  open OMA.TangentDisks349626 in
  intro h
  exact not_weaklyLocallyCompact
    (h radius radius (fun n => by unfold radius; positivity) disks_nested)
