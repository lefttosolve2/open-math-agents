import OMAStatements.S_oeis_a275122

open OMA.S_oeis_a275122

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma oma_odd_count : (oddSites 3).card = 25 := by
  decide

lemma oma_offset_bounds {d : ℤ × ℤ} (h : d ∈ offsets) :
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h <;> subst d <;> decide

lemma oma_stage_count (m : ℕ) : (hexaflakeStage m).card = 7 ^ m := by
  induction m with
  | zero => simp [hexaflakeStage]
  | succ m ih =>
    have hd : (↑(hexaflakeStage m) : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun p => offsets.image (fun d => (3 : ℕ) • p + d)) := by
      intro p hp q hq hn
      apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp ht
      obtain ⟨hd1, hd2, hd3, hd4⟩ := oma_offset_bounds hd
      obtain ⟨he1, he2, he3, he4⟩ := oma_offset_bounds he
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [nsmul_eq_mul] at h1 h2
      change 3 * q.1 + e.1 = 3 * p.1 + d.1 at h1
      change 3 * q.2 + e.2 = 3 * p.2 + d.2 at h2
      exact hn (Prod.ext (by omega) (by omega))
    have hc (p : ℤ × ℤ) : (offsets.image (fun d => (3 : ℕ) • p + d)).card = 7 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
      decide
    rw [hexaflakeStage, Finset.card_biUnion hd]
    simp only [hc, Finset.sum_const]
    rw [nsmul_eq_mul, ih, pow_succ]
    simp

lemma oma_lattice_injective : Function.Injective latticePoint := by
  intro p q h
  have hb := congrArg (fun v : Plane => v.ofLp (1 : Fin 2)) h
  have ha := congrArg (fun v : Plane => v.ofLp (0 : Fin 2)) h
  change Real.sqrt 3 * (p.2 : ℝ) / 2 = Real.sqrt 3 * (q.2 : ℝ) / 2 at hb
  change (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 at ha
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hb' : (p.2 : ℝ) = (q.2 : ℝ) := by
    apply mul_left_cancel₀ hs.ne'
    linarith
  have ha' : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast ha') (by exact_mod_cast hb')

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) := by
  classical
  intro h
  obtain ⟨m, f, hf⟩ := h 2
  change Set.image (fun p => f (latticePoint p)) (hexaflakeStage m : Set (ℤ × ℤ)) =
    Set.image latticePoint (oddSites 3 : Set (ℤ × ℤ)) at hf
  have he : (hexaflakeStage m).image (fun p => f (latticePoint p)) =
      (oddSites 3).image latticePoint := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image] using hf
  have hc := congrArg Finset.card he
  have hinj : Function.Injective (fun p => f (latticePoint p)) :=
    f.injective.comp oma_lattice_injective
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ oma_lattice_injective, oma_stage_count, oma_odd_count] at hc
  have hm : m < 2 := by
    by_contra! hm
    have hle : 7 ^ 2 ≤ 7 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  interval_cases m <;> norm_num at hc
