import OMAStatements.S_mo_321637

open OMA.S_mo_321637 Filter Topology
noncomputable section
variable {n : ℕ} {g : (Fin n → ℝ) → ℝ} {t l : ℝ}

private def Rounds (g : (Fin n → ℝ) → ℝ) (t l : ℝ) :=
  ∀ x, feasible g t l x → ∀ k, ∃ y ∈ mesh g t l k, cost y ≤ cost x + n * width l k

private def Optimal (g : (Fin n → ℝ) → ℝ) (t l : ℝ) :=
  (∀ k, (mesh g t l k).Nonempty) → ∃ z, output g t l z ∧ feasible g t l z ∧
    ∀ y, feasible g t l y → cost z ≤ cost y

private theorem rounded (hl : 0 < l) (hg : Monotone g) : Rounds g t l := by
  intro x hx k
  have hw : 0 < width l k := by
    unfold width
    positivity
  have hend : ((k : ℝ) + 1) * width l k = l := by
    unfold width
    field_simp
  have hcap (i : Fin n) : ⌈x i / width l k⌉₊ ≤ k + 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hw, hend]
    exact le_trans (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
      (Finset.mem_univ i)) hx.2.2
  let j : Fin n → Fin (k + 2) := fun i =>
    ⟨⌈x i / width l k⌉₊, Nat.lt_succ_of_le (hcap i)⟩
  let y : Fin n → ℝ := fun i => (↑(j i).val : ℝ) * width l k
  have hxy : x ≤ y := fun i =>
    (div_le_iff₀ hw).mp (Nat.le_ceil (x i / width l k))
  have hy (i : Fin n) : y i ≤ x i + width l k := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (hx.1 i) hw.le)).le hw.le
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
    exact h
  have hc : cost y ≤ cost x + n * width l k := by
    unfold cost
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i))
  exact ⟨y, ⟨⟨j, rfl⟩, hx.2.1.trans (hg hxy),
    hc.trans (add_le_add_left hx.2.2 _)⟩, hc⟩

private theorem limitBest (hl : 0 < l) (hg : Continuous g) (hr : Rounds g t l) :
    Optimal g t l := by
  intro hne
  have hc : Continuous (cost (n := n)) := by
    unfold cost
    fun_prop
  have hex (k : ℕ) : ∃ x, best g t l k x := by
    have hf : (grid n l k).Finite := Set.finite_range _
    have hm : (mesh g t l k).Finite := hf.subset fun _ h => h.1
    obtain ⟨x, hx, hmin⟩ := hm.isCompact.exists_isMinOn (hne k) hc.continuousOn
    exact ⟨x, hx, fun _ hy => hmin hy⟩
  choose u hu using hex
  have hbox (k : ℕ) : u k ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => l) := by
    obtain ⟨j, hj⟩ := (hu k).1.1
    rw [← hj]
    constructor
    · intro i
      change 0 ≤ (↑(j i).val : ℝ) * width l k
      unfold width
      positivity
    · intro i
      change (↑(j i).val : ℝ) * (l / ((k : ℝ) + 1)) ≤ l
      have hj' : (j i).val ≤ k + 1 := Nat.le_of_lt_succ (j i).isLt
      have hj'' : (↑(j i).val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hj'
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm l]
      exact mul_le_mul_of_nonneg_right hj'' hl.le
  obtain ⟨z, hz, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hbox
  have hw : Tendsto (width l) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => l / ((k : ℝ) + 1)) atTop (𝓝 0)
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul l
  have hb (b : ℝ) (h : ∀ k, cost (u k) ≤ b + n * width l k) : cost z ≤ b := by
    have hlim : Tendsto (fun k => b + (n : ℝ) * width l k) atTop (𝓝 b) := by
      simpa using (hw.const_mul (n : ℝ)).const_add b
    exact le_of_tendsto_of_tendsto' ((hc.tendsto z).comp ht)
      (hlim.comp hφ.tendsto_atTop) (fun k => h (φ k))
  refine ⟨z, ⟨u, hu, φ, hφ, ht⟩, ⟨hz.1, ?_, hb l (fun k => (hu k).1.2.2)⟩, ?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((hg.tendsto z).comp ht)
      (fun k => (hu (φ k)).1.2.1)
  · intro y hy
    apply hb
    intro k
    obtain ⟨x, hx, hxy⟩ := hr y hy k
    exact ((hu k).2 x hx).trans hxy

private theorem assemble (G : (Fin n → Bool) → (Fin n → ℝ) → ℝ)
    (hr : ∀ m, Rounds (G m) t l) (ho : ∀ m, Optimal (G m) t l)
    (binary : Bool) : solves G t l binary := by
  classical
  have covers (m : Fin n → Bool) (x : Fin n → ℝ) (hx : feasible (G m) t l x) :
      ∀ k, (mesh (G m) t l k).Nonempty := by
    intro k
    obtain ⟨y, hy, _⟩ := hr m x hx k
    exact ⟨y, hy⟩
  constructor
  · constructor
    · rintro ⟨m, hm, x, hx⟩
      exact ⟨m, hm, covers m x hx⟩
    · rintro ⟨m, hm, hm'⟩
      obtain ⟨z, _, hz, _⟩ := ho m hm'
      exact ⟨m, hm, z, hz⟩
  · rintro ⟨m, hm, hm'⟩
    let S := {r : Fin n → Bool // allowed binary r ∧ ∀ k, (mesh (G r) t l k).Nonempty}
    have opt (r : S) := ho r.val r.property.2
    let z (r : S) := Classical.choose (opt r)
    have hz (r : S) := Classical.choose_spec (opt r)
    have hs : (Finset.univ : Finset S).Nonempty :=
      ⟨⟨m, hm, hm'⟩, Finset.mem_univ _⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (fun r : S => cost (z r)) hs
    refine ⟨p.val, p.property.1, z p, (hz p).1, (hz p).2.1, ?_⟩
    intro r hallowed y hy
    let u : S := ⟨r, hallowed, covers r y hy⟩
    exact (hp u (Finset.mem_univ u)).trans ((hz u).2.2 y hy)

private theorem regular {q d a b c : ℝ} {s : Fin n → ℝ} (hq : 0 < q)
    (hd : 0 < d) (ha : 0 < a) (hs : ∀ i, 0 < s i) (m : Fin n → Bool) :
    Monotone (gain q d a b c s m) ∧ Continuous (gain q d a b c s m) := by
  constructor
  · intro x y hxy
    apply Finset.sum_le_sum
    intro i _
    split
    · apply sub_le_sub_right
      apply div_le_div_of_nonneg_left hq.le (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (hxy i) (mul_pos ha (hs i)).le) _)) hd.le) _
    · exact le_rfl
  · unfold gain
    apply continuous_finsetSum
    intro i _
    split
    · apply Continuous.sub _ continuous_const
      apply Continuous.div continuous_const
      · fun_prop
      · intro x
        positivity
    · exact continuous_const

end

theorem OMA.solution : type_of% @OMA.S_mo_321637.main := by
  intro n q d a b c t l s hq hd ha _ _ _ hl hs _ binary
  have reg := regular (b := b) (c := c) hq hd ha hs
  have hr (m : Fin n → Bool) : Rounds (gain q d a b c s m) t l :=
    rounded hl (reg m).1
  exact assemble _ hr (fun m => limitBest hl (reg m).2 (hr m)) binary
