import OMAStatements.S_mo_285791

/- Independently written coordinate/threshold-record proof. Prior negative answer:
Fedja, MO285791 comment706189; statement/record strategy: @Aryan-Poonacha PR102530. -/

namespace D8Pack
open Finset

def threshold {d : ℕ} (f : Fin d → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => k ≤ f j).card

lemma threshold_le {d : ℕ} (f : Fin d → ℕ) (k : ℕ) : threshold f k ≤ d := by
  unfold threshold
  calc
    _  ≤  (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := by simp

lemma threshold_iff {d : ℕ} (f : Fin d → ℕ) (hf : Antitone f) (i : Fin d) (k : ℕ) :
    i.val < threshold f k  ↔  k ≤ f i := by
  constructor
  · intro h
    by_contra hk
    have hs : (Finset.univ.filter fun j => k ≤ f j) ⊆ Finset.Iio i := by
      intro j hj
      have hjk : k ≤ f j := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      by_contra hji
      have hij : i ≤ j := le_of_not_gt hji
      have hh := hf hij
      omega
    have hc := Finset.card_le_card hs
    have hc' : threshold f k ≤ i.val := by simpa [threshold] using hc
    omega
  · intro hk
    have hs : Finset.Iic i ⊆ (Finset.univ.filter fun j => k ≤ f j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans (hf (Finset.mem_Iic.mp hj))⟩
    have hc := Finset.card_le_card hs
    have hc' : i.val+1 ≤ threshold f k := by simpa [threshold] using hc
    omega

lemma prefix_mass {d : ℕ} (f : Fin d → ℕ) (hf : Antitone f) (i : Fin d) :
    (i.val+1)*f i ≤ ∑ j, f j := by
  calc
    (i.val+1)*f i = ∑ j ∈ Finset.Iic i, f i := by simp [nsmul_eq_mul]
    _  ≤  ∑ j ∈ Finset.Iic i, f j :=
      Finset.sum_le_sum fun j hj => hf (Finset.mem_Iic.mp hj)
    _  ≤  ∑ j, f j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma tail_bound {d M K : ℕ} (f : Fin d → ℕ) (hf : Antitone f)
    (hm : (∑ j, f j) ≤ M) (hK : M < K^2) (i : Fin d) (hi : K ≤ i.val) : f i ≤ K := by
  by_contra h
  have hv : K+1 ≤ f i := by omega
  have hn : K+1 ≤ i.val+1 := by omega
  have hp := (prefix_mass f hf i).trans hm
  have hh := Nat.mul_le_mul hn hv
  nlinarith

end D8Pack

namespace D8Pack
open Finset

def headRecord {d K : ℕ} (f : Fin d → ℕ) (j : Fin K) : ℕ :=
  if h : j.val < d then f ⟨j.val,h⟩ else 0

lemma recover {d M K : ℕ} (f g : Fin d → ℕ) (hf : Antitone f) (hg : Antitone g)
    (hMf : (∑ j, f j) ≤ M) (hMg : (∑ j, g j) ≤ M) (hK : M < K^2)
    (hp : (headRecord f : Fin K → ℕ)=headRecord g)
    (ht : ∀ k : Fin K, threshold f (k.val+1)=threshold g (k.val+1)) : f=g := by
  funext i
  by_cases hi : i.val < K
  · have hh := congrFun hp ⟨i.val,hi⟩
    simpa [headRecord,i.isLt] using hh
  · have hiK : K ≤ i.val := by omega
    have hfi : f i ≤ K := tail_bound f hf hMf hK i hiK
    have hgi : g i ≤ K := tail_bound g hg hMg hK i hiK
    have he (k : ℕ) (hk0 : 0 < k) (hkK : k ≤ K) : k ≤ f i  ↔  k ≤ g i := by
      have hk : k-1+1=k := by omega
      have hc : threshold f k=threshold g k := by
        simpa only [hk] using ht ⟨k-1,by omega⟩
      rw [← threshold_iff f hf i k,← threshold_iff g hg i k,hc]
    apply Nat.le_antisymm
    · by_cases hz : f i=0
      · omega
      · exact (he (f i) (by omega) hfi).mp le_rfl
    · by_cases hz : g i=0
      · omega
      · exact (he (g i) (by omega) hgi).mpr le_rfl

abbrev Records (d M K : ℕ) :=
  (Fin K → Fin (M+1)) × (Fin K → Fin (d+1))

def code {d M K : ℕ} (f : Fin d → ℕ) (hf : ∀ i, f i ≤ M) : Records d M K :=
  (fun j => ⟨headRecord f j,by
    unfold headRecord
    split_ifs with h
    · exact Nat.lt_succ_of_le (hf _)
    · omega⟩,
   fun j => ⟨threshold f (j.val+1),Nat.lt_succ_of_le (threshold_le f _)⟩)

lemma code_inj {d M K : ℕ} (f g : Fin d → ℕ) (hf : Antitone f) (hg : Antitone g)
    (hMf : (∑ j, f j) ≤ M) (hMg : (∑ j, g j) ≤ M) (hK : M < K^2)
    (hbf : ∀ i, f i ≤ M) (hbg : ∀ i, g i ≤ M)
    (he : code (K := K) f hbf=code g hbg) : f=g := by
  apply recover f g hf hg hMf hMg hK
  · funext j
    exact congrArg Fin.val (congrFun (congrArg Prod.fst he) j)
  · intro j
    exact congrArg Fin.val (congrFun (congrArg Prod.snd he) j)

lemma bounded_card {N d M K : ℕ} (f : Fin N → Fin d → ℕ)
    (hf : ∀ a, Antitone (f a)) (hm : ∀ a, (∑ j, f a j) ≤ M)
    (hK : M < K^2) (hinj : Function.Injective f) :
    N ≤ (M+1)^K*(d+1)^K := by
  have hb (a : Fin N) (i : Fin d) : f a i ≤ M :=
    (Finset.single_le_sum (f := f a) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hm a)
  let enc : Fin N → Records d M K := fun a => code (f a) (hb a)
  have he : Function.Injective enc := by
    intro a b hab
    apply hinj
    exact code_inj (f a) (f b) (hf a) (hf b) (hm a) (hm b) hK (hb a) (hb b) hab
  have hc := Fintype.card_le_of_injective enc he
  simpa [Records] using hc

end D8Pack

namespace D8Pack
open Filter Asymptotics
open scoped Topology

lemma entropy_growth (τ : ℝ) (hτ : 0 < τ) :
    ∃ K0 : ℕ, 2 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      (K : ℝ)^(4*K) < Real.exp (τ*((K : ℝ)-1)^2) := by
  have he : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (τ/32)*‖x‖ :=
    (isLittleO_iff.mp Real.isLittleO_log_id_atTop) (by positivity)
  have hn : ∀ᶠ k : ℕ in atTop, ‖Real.log (k : ℝ)‖ ≤ (τ/32)*‖(k : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).eventually he
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp hn
  refine ⟨max 2 K0,le_max_left _ _,?_⟩
  intro K hK
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hKp : (0 : ℝ) < K := by linarith
  have hh := hK0 K ((le_max_right _ _).trans hK)
  have hl : Real.log (K : ℝ) ≤ (τ/32)*(K : ℝ) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K)] using hh
  have hs : (K : ℝ)^2/8 < ((K : ℝ)-1)^2 := by
    nlinarith [sq_nonneg ((K : ℝ)-2),sq_pos_of_pos hKp]
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(K : ℝ) by positivity)
  have ht := mul_lt_mul_of_pos_left hs hτ
  have hlog : 4*(K : ℝ)*Real.log (K : ℝ) < τ*((K : ℝ)-1)^2 := by
    nlinarith
  have hp : (K : ℝ)^(4*K)=Real.exp (4*(K : ℝ)*Real.log (K : ℝ)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hKp]
    congr 1
    push_cast
    ring
  rw [hp]
  exact Real.exp_lt_exp.mpr hlog

end D8Pack

namespace D8Pack
open Finset

noncomputable def rounded {d : ℕ} (a : ℝ) (p : Fin d → ℝ) : Fin d → ℕ :=
  fun i => Nat.floor (a*p i)

lemma rounded_antitone {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (p : Fin d → ℝ)
    (hp : Antitone p) : Antitone (rounded a p) := by
  intro i j hij
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (hp hij) ha)

lemma rounded_mass {d M : ℕ} (a : ℝ) (ha : 0 ≤ a) (p : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1) (hM : a ≤ (M : ℝ)) :
    (∑ i, rounded a p i) ≤ M := by
  have h : ((∑ i, rounded a p i) : ℝ) ≤ (M : ℝ) := by
    push_cast
    calc
      ∑ i, (rounded a p i : ℝ) ≤ ∑ i, a*p i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.floor_le (mul_nonneg ha (hp i))
      _ = a := by rw [← Finset.mul_sum,hs,mul_one]
      _ ≤ M := hM
  exact_mod_cast h

lemma rounded_distance {d : ℕ} (a : ℝ) (ha : 0 < a) (p q : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : rounded a p=rounded a q) :
    (∑ i, |p i-q i|) ≤ (d : ℝ)/a := by
  have hi (i : Fin d) : |p i-q i| ≤ 1/a := by
    have hf := congrFun he i
    change Nat.floor (a*p i)=Nat.floor (a*q i) at hf
    have hp0 := Nat.floor_le (mul_nonneg ha.le (hp i))
    have hq0 := Nat.floor_le (mul_nonneg ha.le (hq i))
    have hp1 := Nat.lt_floor_add_one (a*p i)
    have hq1 := Nat.lt_floor_add_one (a*q i)
    rw [hf] at hp0 hp1
    have hh : |a*(p i-q i)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    rw [abs_mul,abs_of_pos ha] at hh
    apply (le_div_iff₀ ha).mpr
    nlinarith
  calc
    ∑ i, |p i-q i| ≤ ∑ _i : Fin d, 1/a := Finset.sum_le_sum fun i _ => hi i
    _ = (d : ℝ)/a := by simp [div_eq_mul_inv]

lemma scale_bounds (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    d ≤ Nat.ceil ((d : ℝ)/δ) ∧
      (Nat.ceil ((d : ℝ)/δ) : ℝ) ≤ 2*((d : ℝ)/δ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (d : ℝ) ≤ (d : ℝ)/δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa using mul_le_mul_of_nonneg_left hδ1
      (show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d)
  have hceil := Nat.le_ceil ((d : ℝ)/δ)
  constructor
  · exact_mod_cast ha.trans hceil
  · have hapos : 0 ≤ (d : ℝ)/δ := by positivity
    have hc := Nat.ceil_lt_add_one hapos
    linarith

end D8Pack

namespace D8Pack
open Finset Filter
open scoped Topology

lemma square_card {N d M K : ℕ} (f : Fin N → Fin d → ℕ)
    (hf : ∀ a, Antitone (f a)) (hm : ∀ a, (∑ j, f a j) ≤ M)
    (hdM : d ≤ M) (hKM : M+1 ≤ K^2) (hinj : Function.Injective f) :
    N ≤ K^(4*K) := by
  have hK : M < K^2 := by omega
  calc
    N ≤ (M+1)^K*(d+1)^K := bounded_card f hf hm hK hinj
    _ ≤ (K^2)^K*(K^2)^K := by gcongr <;> omega
    _ = K^(4*K) := by
      rw [← pow_add,← pow_mul]
      congr 1
      ring

lemma card_subexp (τ : ℝ) (hτ : 0 < τ) :
    ∃ D : ℕ, ∀ (N d M : ℕ) (f : Fin N → Fin d → ℕ),
      D ≤ M → d ≤ M → (∀ a, Antitone (f a)) →
      (∀ a, (∑ j, f a j) ≤ M) → Function.Injective f →
      (N : ℝ) < Real.exp (τ*(M : ℝ)) := by
  obtain ⟨K0,hK02,hG⟩ := entropy_growth τ hτ
  refine ⟨K0^2,?_⟩
  intro N d M f hM hdM hf hm hinj
  let K := Nat.sqrt M+1
  have hKM : M+1 ≤ K^2 := by
    simpa only [K,pow_two] using Nat.succ_le_succ_sqrt M
  have hK0 : K0 ≤ K := (Nat.le_sqrt'.mpr hM).trans (Nat.le_succ _)
  have hc : N ≤ K^(4*K) := square_card f hf hm hdM hKM hinj
  have hcr : (N : ℝ) ≤ (K : ℝ)^(4*K) := by exact_mod_cast hc
  have hsq : ((K : ℝ)-1)^2 ≤ (M : ℝ) := by
    have hh : (Nat.sqrt M : ℝ)^2 ≤ (M : ℝ) := by exact_mod_cast Nat.sqrt_le' M
    simpa [K] using hh
  have he : Real.exp (τ*((K : ℝ)-1)^2) ≤ Real.exp (τ*(M : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hτ.le)
  exact hcr.trans_lt ((hG K hK0).trans_le he)

end D8Pack

namespace D8Pack
open Finset Filter

lemma full : ∀ (ε : ℝ), 0 < ε →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ D : ℕ,
      ∃ (d N : ℕ) (p : Fin N → Fin d → ℝ),
        D ≤ d ∧ Real.exp (t * (d : ℝ)) ≤ (N : ℝ) ∧
        (∀ a : Fin N, Antitone (p a) ∧ (∀ i, 0 ≤ p a i) ∧
          (∑ i : Fin d, p a i) = 1) ∧
        ∀ a b : Fin N, a ≠ b → ε < ∑ i : Fin d, |p a i - p b i|  := by
  intro ε hε
  rintro ⟨t,ht,h⟩
  let δ : ℝ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let τ : ℝ := t*δ/2
  have hτ : 0 < τ := by positivity
  obtain ⟨D,hD⟩ := card_subexp τ hτ
  obtain ⟨d,N,p,hd,hexp,hP,hsep⟩ := h (max 1 D)
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hd0 : (0 : ℝ) < d := by
    have hh : 0 < d := by omega
    exact_mod_cast hh
  let a : ℝ := (d : ℝ)/δ
  let M : ℕ := Nat.ceil a
  let f : Fin N → Fin d → ℕ := fun j => rounded a (p j)
  have ha : 0 < a := div_pos hd0 hδ
  have hs := scale_bounds d hd1 δ hδ hδ1
  have hdM : d ≤ M := hs.1
  have hM2 : (M : ℝ) ≤ 2*((d : ℝ)/δ) := hs.2
  have hf (j : Fin N) : Antitone (f j) := rounded_antitone a ha.le (p j) (hP j).1
  have hm (j : Fin N) : (∑ i, f j i) ≤ M :=
    rounded_mass a ha.le (p j) (hP j).2.1 (hP j).2.2 (Nat.le_ceil a)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    have hfar := hsep i j hij
    have hnear := rounded_distance a ha (p i) (p j) (hP i).2.1 (hP j).2.1 he
    have hdiv : (d : ℝ)/a=δ := by
      dsimp [a]
      field_simp [ne_of_gt hd0,ne_of_gt hδ] <;> ring
    rw [hdiv] at hnear
    linarith
  have hDM : D ≤ M := ((le_max_right _ _).trans hd).trans hdM
  have hcount := hD N d M f hDM hdM hf hm hinj
  have hτM : τ*(M : ℝ) ≤ t*(d : ℝ) := by
    calc
      τ*(M : ℝ) ≤ τ*(2*((d : ℝ)/δ)) := mul_le_mul_of_nonneg_left hM2 hτ.le
      _ = t*(d : ℝ) := by
        dsimp [τ]
        field_simp [ne_of_gt hδ] <;> ring
  have hend : (N : ℝ) < Real.exp (t*(d : ℝ)) :=
    hcount.trans_le (Real.exp_le_exp.mpr hτM)
  exact (not_lt_of_ge hexp) hend

end D8Pack


theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  exact D8Pack.full
