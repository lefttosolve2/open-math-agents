import OMAStatements.S_mo_163388
noncomputable section
namespace OMA.S_mo_163388

def angle (n j : ℕ) : ℝ := 2*Real.pi*j/n
def value (n j : ℕ) : ℝ := 2*Real.cos (angle n j)
def energy (n : ℕ) : ℝ := 2-1/(n:ℝ)

theorem fourier (n : ℕ) [NeZero n] (j : ℕ) : eigen n (value n j) := by
  let χ := ZMod.stdAddChar (N:=n)
  let f : ZMod n → ℂ := fun x => χ ((j : ZMod n)*x)
  have hp : χ (j : ZMod n)=Complex.exp ((angle n j : ℂ)*Complex.I) := by
    have h := ZMod.stdAddChar_coe (N:=n) (j:ℤ)
    push_cast at h
    convert h using 1
    unfold angle
    push_cast
    congr 1; ring
  have hm : χ (-(j : ZMod n))=Complex.exp (-((angle n j : ℂ)*Complex.I)) := by
    rw [AddChar.map_neg_eq_inv,hp,Complex.exp_neg]
  have hc : χ (j : ZMod n) + χ (-(j : ZMod n)) = (value n j : ℂ) := by
    rw [hp,hm]; unfold value
    push_cast
    rw [Complex.cos]; ring_nf
  refine ⟨f,?_,?_⟩
  · intro h; have h0 := congrFun h 0
    simp [f,AddChar.map_zero_eq_one] at h0
  · intro x
    change χ (_*(x+1))+χ (_*(x-1))= _ * χ (_*x)
    rw [mul_add,mul_sub,mul_one,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,←hc]
    ring

theorem band (m : ℕ) : ∃ E ∈ Set.Ioo (-2:ℝ) 2, ∃ S : Finset ℝ, S.card=m ∧
    ∀ z ∈ S, eigen (size m) z ∧ (size m:ℝ)*(z-E) ∈ Set.Icc (-1:ℝ) 1 := by
  let n := size m
  have hn : 0<n := by dsimp [n,size]; positivity
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by positivity
  let : NeZero n := ⟨hn.ne'⟩
  have hsize : (n:ℝ)=64*((m:ℝ)+1)^2 := by simp [n,size]
  have hangle (j : ℕ) (hj : j < m) : angle n j ∈ Set.Icc 0 Real.pi := by
    refine ⟨by unfold angle; positivity,?_⟩
    unfold angle; rw [div_le_iff₀ hn0]
    have h2 : 2*(j:ℝ) ≤ (n:ℝ) := by
      have hh : (j:ℝ) < m := by exact_mod_cast hj
      rw [hsize]; nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) Real.pi_pos.le]
  have hinj : Set.InjOn (value n) (↑(Finset.range m):Set ℕ) := by
    intro i hi j hj he
    have hcos : Real.cos (angle n i)=Real.cos (angle n j) := by
      unfold value at he; linarith
    have ha := Real.strictAntiOn_cos.injOn (hangle _ (Finset.mem_range.mp hi))
      (hangle _ (Finset.mem_range.mp hj)) hcos
    unfold angle at ha
    have ht := (div_left_inj' hn0.ne').mp ha
    exact_mod_cast (mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) ht)
  have hE : energy n ∈ Set.Ioo (-2:ℝ) 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hn1
    unfold energy; constructor <;> linarith [one_div_pos.mpr hn0]
  refine ⟨energy n,hE,(Finset.range m).image (value n),?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj,Finset.card_range]
  · intro z hz; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨fourier n j,?_⟩
    have hjm : (j:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hj
    have hb : (2*Real.pi*(j:ℝ))^2 ≤ (n:ℝ) := by
      have hpos : 0≤2*Real.pi*(j:ℝ) := by positivity
      have hu : 2*Real.pi*(j:ℝ) ≤ 8*((m:ℝ)+1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (Nat.cast_nonneg (α:=ℝ) j)]
      rw [hsize]; nlinarith [sq_le_sq' (by linarith : -(8*((m:ℝ)+1)) ≤ 2*Real.pi*j) hu]
    have hsmall : (n:ℝ)*(angle n j)^2 ≤ 1 := by
      calc
        _ = (2*Real.pi*(j:ℝ))^2 / n := by unfold angle; field_simp
        _ ≤ 1 := (div_le_one hn0).mpr hb
    have hbound := Real.one_sub_sq_div_two_le_cos (x:=angle n j)
    have hc := Real.cos_le_one (angle n j)
    have hz : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
    change (n:ℝ)*(value n j-energy n) ∈ Set.Icc (-1:ℝ) 1
    unfold value energy
    constructor <;> nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hbound),
      mul_nonneg hn0.le (sub_nonneg.mpr hc)]

theorem unbounded (p C : ℝ) (hp : 1≤p) :
    ∃ (n : ℕ) (E : ℝ) (S : Finset ℝ), 0<n ∧ E ∈ Set.Ioo (-2:ℝ) 2 ∧
      C < (S.card:ℝ)^p ∧ ∀ z ∈ S, eigen n z ∧ (n:ℝ)*(z-E) ∈ Set.Icc (-1:ℝ) 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max C 1)
  obtain ⟨E,hE,S,hs,hz⟩ := band m
  refine ⟨size m,E,S,by unfold size; positivity,hE,?_,hz⟩
  rw [hs]
  exact ((le_max_left ..).trans_lt hm).trans_le
    (Real.self_le_rpow_of_one_le ((le_max_right ..).trans hm.le) hp)

open MeasureTheory ProbabilityTheory
theorem zero_law (n : ℕ) :
    iIndepFun (@potential n) law ∧
    (∀ i j : ZMod n, IdentDistrib (potential i) (potential j) law law) ∧
    (∀ i : ZMod n, (∫ ω, potential i ω ∂law) = 0 ∧ MemLp (potential i) 2 law) := by
  classical
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_,
    fun _ _ => IdentDistrib.refl aemeasurable_const,fun i => ?_⟩
  · intro S sets _
    by_cases H : ∀ i ∈ S, (0:ℝ) ∈ sets i
    · have hi : () ∈ ⋂ i ∈ S, potential i ⁻¹' sets i := by simpa [potential] using H
      rw [Measure.dirac_apply_of_mem hi]
      symm
      apply Finset.prod_eq_one; intro i h
      exact Measure.dirac_apply_of_mem (H i h)
    · push Not at H
      obtain ⟨i,hi,hn⟩ := H
      have he : (⋂ j ∈ S, potential j ⁻¹' sets j) = ∅ := by
        ext ω; simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_empty_iff_false,iff_false]
        exact fun h => hn (h i hi)
      have he' : potential i ⁻¹' sets i = ∅ := by ext ω; simp [potential,hn]
      rw [he,measure_empty,Finset.prod_eq_zero hi (by rw [he',measure_empty])]
  · simp [potential]

theorem moment_witness (p C : ℝ) (hp : 1 ≤ p) :
    ∃ (n : ℕ) (E : ℝ) (S : Finset ℝ), 0 < n ∧ E ∈ Set.Ioo (-2:ℝ) 2 ∧
      C < (∫ _ : Unit, (S.card:ℝ)^p ∂law) ∧
      ∀ z ∈ S, eigen n z ∧ (n:ℝ)*(z-E) ∈ Set.Icc (-1:ℝ) 1 := by
  simpa using unbounded p C hp

end OMA.S_mo_163388

open OMA.S_mo_163388 in
theorem OMA.solution : type_of% @OMA.S_mo_163388.main :=
  ⟨zero_law, band, moment_witness⟩
