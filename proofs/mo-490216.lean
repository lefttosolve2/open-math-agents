import OMAStatements.S_mo_490216
open MeasureTheory Set Filter Topology OMA.S_mo_490216

noncomputable section

private def d (n : ℕ) : ℝ := (1/16 : ℝ)^n

private lemma dp (n : ℕ) : 0 < d n := by unfold d; positivity

private def C (q : ℕ → ℝ) : ℕ → Set ℝ
| 0 => Icc 0 1
| n+1 => {x | ∃ a, x ∈ Icc a (a + d (n+1)) ∧
    Icc a (a + d (n+1)) ⊆ C q n ∧
    (a + d (n+1) ≤ q n - d (n+1) ∨ q n + d (n+1) ≤ a)}

private lemma piece (q : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ C q n) :
    ∃ a, x ∈ Icc a (a + d n) ∧ Icc a (a + d n) ⊆ C q n := by
  cases n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa [C, d] using hx
    · simp [C, d]
  | succ n =>
    rw [C] at hx ⊢
    obtain ⟨a,h,hc,he⟩ := hx
    exact ⟨a,h,fun _ h' => ⟨a,h',hc,he⟩⟩

private lemma keep (q : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ C q n)
    (ho : x ∉ box (q n) (2*d (n+1))) : x ∈ C q (n+1) := by
  obtain ⟨a,⟨ha,hb⟩,hc⟩ := piece q n hx
  have hd : d (n+1) ≤ d n := by
    have h := dp n
    unfold d at *
    rw [pow_succ]
    linarith
  have hp := dp (n+1)
  obtain ⟨z,haz,hzx,hxz,hza⟩ :
      ∃ z, a ≤ z ∧ z ≤ x ∧ x ≤ z+d (n+1) ∧ z+d (n+1) ≤ a+d n := by
    by_cases h : x ≤ a + d (n+1)
    · exact ⟨a,le_rfl,ha,h,by linarith⟩
    · exact ⟨x - d (n+1),by linarith,by linarith,by linarith,by linarith⟩
  rw [C]
  refine ⟨z,⟨hzx,hxz⟩,(Icc_subset_Icc haz hza).trans hc,?_⟩
  by_contra! h
  exact ho ⟨by linarith [h.1],by linarith [h.2]⟩

private def finalSet (q : ℕ → ℝ) := closure (⋂ n, C q n)

private lemma amount (q : ℕ → ℝ) (n : ℕ) {a : ℝ}
    (h : Icc a (a + d n) ⊆ C q n) :
    ENNReal.ofReal (d n / 2) ≤ volume (finalSet q ∩ Icc a (a + d n)) := by
  let U (i : ℕ) := box (q (n+i)) (2*d (n+i+1))
  have hcov : Icc a (a + d n) ⊆ (finalSet q ∩ Icc a (a + d n)) ∪ ⋃ i, U i := by
    intro x hx
    by_cases hu : x ∈ ⋃ i, U i
    · exact Or.inr hu
    refine Or.inl ⟨subset_closure (mem_iInter.mpr ?_),hx⟩
    have hanti : Antitone (C q) := by
      apply antitone_nat_of_succ_le
      intro k y hy
      rw [C] at hy
      obtain ⟨b,hy,hb,_⟩ := hy
      exact hb hy
    intro k
    rcases le_total k n with hk|hk
    · exact hanti hk (h hx)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction i with
    | zero => exact h hx
    | succ i ih => exact keep q (n+i) ih (fun h' => hu (mem_iUnion.mpr ⟨i,h'⟩))
  have hsum := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).mul_left (d n / 4)
  have hvol (i : ℕ) : volume (U i) =
      ENNReal.ofReal (d n / 4 * (1/16:ℝ)^i) := by
    simp only [U, box, Real.volume_Icc, d, pow_add, pow_one]
    congr 1
    ring
  have hp := dp n
  have htail : volume (⋃ i, U i) ≤ ENNReal.ofReal (d n / 2) := by
    refine (measure_iUnion_le U).trans ?_
    simp_rw [hvol]
    rw [← ENNReal.ofReal_tsum_of_nonneg (by intro i; positivity) hsum.summable,
        hsum.tsum_eq]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hle := (measure_mono hcov (μ := volume)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl htail))
  rw [Real.volume_Icc, add_sub_cancel_left] at hle
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := d n / 2))).mp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show d n / 2 + d n / 2 = d n by ring]
  exact hle


private lemma thick (q : ℕ → ℝ) : Thick (finalSet q) := by
  have near (x : ℝ) (hx : x ∈ finalSet q) (n : ℕ) :
      ENNReal.ofReal (d n / 2) ≤ volume (finalSet q ∩ box x (2 * d n)) := by
    obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff.mp hx (d n) (dp n)
    obtain ⟨a,⟨ha,hb⟩,hc⟩ := piece q n (mem_iInter.mp hy n)
    rw [Real.dist_eq, abs_lt] at h
    exact (amount q n hc).trans (measure_mono
      (inter_subset_inter_right _ (Icc_subset_Icc (by linarith) (by linarith))))
  refine ⟨fun n => 2*d n,fun n => mul_pos (by norm_num) (dp n),?_,?_⟩
  · simpa [d] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
        (by norm_num)).const_mul 2
  intro x hx y hy n
  have hp := dp n
  rw [show (2*d n)^2 / 16 = d n / 2 * (d n / 2) by ring,
    ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul' (near x hx n) (near y hy n)).trans_eq
    (Measure.prod_prod (μ := volume) (ν := volume) _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_490216.main := by
  obtain ⟨p,hp⟩ := exists_surjective_nat ℚ
  let q (n : ℕ) := (p n : ℝ)
  let K := finalSet q
  have hcl : IsClosed K := isClosed_closure
  have hs : K ⊆ Icc 0 1 :=
    closure_minimal (fun _ hz => by simpa [C] using mem_iInter.mp hz 0) isClosed_Icc
  have hne : K.Nonempty := by
    have h := amount q 0 (a := 0) (by simp [C, d])
    by_contra hem
    have he : finalSet q = ∅ := not_nonempty_iff_eq_empty.mp hem
    norm_num [he, d] at h
  have hirr (r : ℚ) : (r : ℝ) ∉ K := by
    obtain ⟨n,rfl⟩ := hp r
    intro hr
    obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp hr (d (n+1)) (dp _)
    have hc := mem_iInter.mp hx (n+1)
    rw [C] at hc
    obtain ⟨a,⟨ha,hb⟩,_,hl|hl⟩ := hc <;>
      change dist (q n) x < d (n+1) at h <;>
      rw [Real.dist_eq, abs_lt] at h <;> linarith
  refine ⟨K,hcl,hne,hs,hirr,(isOpen_Ioo.prod isOpen_Ioo).sdiff (hcl.prod hcl),
    thick q,?_⟩
  intro u hu
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hco,hval⟩ := hu (x,x) ⟨hx,hx⟩
  have he : ∀ᶠ y : ℝ in 𝓝 x, y ∈ Ioo (-1 : ℝ) 2 ∧ 1/2 < u (y,y) := by
    have hxx := hs hx
    have hmem : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hxx.1],by linarith [hxx.2]⟩
    have hd : Tendsto (fun y => u (y,y)) (𝓝 x) (𝓝 (u (x,x))) :=
      hco.tendsto.comp (tendsto_id.prodMk_nhds tendsto_id)
    exact (isOpen_Ioo.eventually_mem hmem).and
      (hd.eventually (lt_mem_nhds (by rw [hval]; norm_num)))
  obtain ⟨a,ha⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (isOpen_interior (s := {y | y ∈ Ioo (-1 : ℝ) 2 ∧ 1/2 < u (y,y)}))
    ⟨x,mem_interior_iff_mem_nhds.mpr he⟩
  obtain ⟨ha1,ha2⟩ := interior_subset ha
  refine ⟨a,⟨⟨ha1,ha1⟩,fun h => hirr a h.1⟩,ha2,
    fun n => 1 / ((n : ℝ)+1),fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  intro ν _ hg
  have hz (n : ℕ) : (∫ z, datum K z ∂(ν n)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg n] with z h
    have hno : z ∉ K ×ˢ K := by
      rintro ⟨hx',hy'⟩
      obtain ⟨m,hm|hm⟩ := h
      · apply hirr (a + m * (1 / ((n : ℚ)+1)))
        push_cast
        rwa [← hm]
      · apply hirr (a + m * (1 / ((n : ℚ)+1)))
        push_cast
        rwa [← hm]
    simp [datum,hno]
  refine ⟨hz,fun ht => ?_⟩
  simp_rw [hz] at ht
  have hh := tendsto_nhds_unique ht tendsto_const_nhds
  linarith

end

