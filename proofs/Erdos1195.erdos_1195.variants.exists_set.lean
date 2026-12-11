import FormalConjectures.ErdosProblems.«1195»

open MeasureTheory Set

private noncomputable def L (x : ℝ) : ℝ := Real.logb 2 x
private def F1 (θ q M : ℕ) : Prop := ∀ m, 1 ≤ m → m ≤ M → ∃ k : ℤ, |(θ : ℝ) * L m - k| < 1 / (q : ℝ)
private def Dset (θ q i : ℕ) : Set ℝ := {x | 0 < x ∧ ⌊L x⌋ = (i : ℤ) ∧ ⌊((q : ℝ) * θ) * L x⌋ = (q : ℤ) * ⌊(θ : ℝ) * L x⌋}
private def Bset (θ q : ℕ) : Set ℝ := {x | 0 < x ∧ Int.fract ((θ : ℝ) * L x + 1 / (q : ℝ)) < 3 / (q : ℝ)}
private def atom (T : ℕ) (a : ℤ) : Set ℝ := {x | 0 < x ∧ ⌊(T : ℝ) * L x⌋ = a}

private lemma dirichlet (M : ℕ) : ∀ T > 0, ∀ q > 0, ∃ θ > 0, T ∣ θ ∧ F1 θ q M := by
  induction M with
  | zero => intro T hT q _; exact ⟨T, hT, dvd_rfl, fun _ _ _ => by omega⟩
  | succ M ih =>
    intro T hT q hq
    obtain ⟨θ', hθ', hdvd, hF⟩ := ih T hT (q * q) (Nat.mul_pos hq hq)
    obtain ⟨t, ht0, htq, ht⟩ := Real.exists_nat_abs_mul_sub_round_le ((θ' : ℝ) * L ((M + 1 : ℕ) : ℝ)) hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have htR : (0 : ℝ) < t := by exact_mod_cast ht0
    have htqR : (t : ℝ) ≤ q := by exact_mod_cast htq
    refine ⟨t * θ', Nat.mul_pos ht0 hθ', Dvd.dvd.mul_left hdvd t, fun m h1 h2 => ?_⟩
    rcases Nat.lt_or_ge M m with h | h
    · obtain rfl : m = M + 1 := by omega
      refine ⟨round ((t : ℝ) * ((θ' : ℝ) * L ((M + 1 : ℕ) : ℝ))), ?_⟩
      rw [show ((t * θ' : ℕ) : ℝ) * L ((M + 1 : ℕ) : ℝ) = t * ((θ' : ℝ) * L ((M + 1 : ℕ) : ℝ)) by push_cast; ring]
      exact ht.trans_lt (one_div_lt_one_div_of_lt hqR (by linarith))
    · obtain ⟨k, hk⟩ := hF m h1 h
      refine ⟨t * k, ?_⟩
      rw [show ((t * θ' : ℕ) : ℝ) * L m - ((t * k : ℤ) : ℝ) = t * ((θ' : ℝ) * L m - k) by push_cast; ring, abs_mul, abs_of_pos htR]
      rw [show (1 : ℝ) / ((q * q : ℕ) : ℝ) = 1 / q / q by push_cast; field_simp] at hk
      exact (mul_le_mul_of_nonneg_right htqR (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hk hqR).trans_eq (by field_simp))

private lemma key_d {θ q j : ℕ} (hq : 3 ≤ q) (hF : F1 θ q (2 ^ (j + 1))) {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (hy : (m : ℝ) * x ∈ Dset θ q j) : x ∈ Bset θ q := by
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hm2 : m ≤ 2 ^ (j + 1) := by
    have h1 : L ((m : ℝ) * x) < (j : ℝ) + 1 := by have := Int.lt_floor_add_one (L ((m : ℝ) * x)); rw [hy1] at this; exact_mod_cast this
    have h2 : (m : ℝ) * x < (2 : ℝ) ^ (j + 1) := by
      have := (Real.logb_lt_iff_lt_rpow (by norm_num) hy0).1 h1
      rwa [show (2 : ℝ) ^ ((j : ℝ) + 1) = (2 : ℝ) ^ (j + 1) by rw [← Real.rpow_natCast]; push_cast; rfl] at this
    exact (by exact_mod_cast (by nlinarith : (m : ℝ) < (2 : ℝ) ^ (j + 1)) : m < 2 ^ (j + 1)).le
  obtain ⟨k, hk⟩ := hF m hm hm2
  have hLmul : L ((m : ℝ) * x) = L m + L x := Real.logb_mul (by positivity) (by positivity)
  set n := ⌊(θ : ℝ) * L ((m : ℝ) * x)⌋
  have hf0 : (n : ℝ) ≤ (θ : ℝ) * L ((m : ℝ) * x) := Int.floor_le _
  have hf1 : (θ : ℝ) * L ((m : ℝ) * x) - n < 1 / q := by
    have h1 := Int.lt_floor_add_one (((q : ℝ) * θ) * L ((m : ℝ) * x)); rw [hy2] at h1; push_cast at h1
    rw [lt_div_iff₀ hq0]; nlinarith
  rw [abs_lt] at hk; rw [hLmul] at hf0 hf1
  have h3q : (3 : ℝ) / q ≤ 1 := (div_le_one hq0).2 hqR
  have e3 : (3 : ℝ) / q = 1 / q + 1 / q + 1 / q := by ring
  have hfr : Int.fract ((θ : ℝ) * L x + 1 / q) = (θ : ℝ) * L x + 1 / q - ((n - k : ℤ) : ℝ) :=
    Int.fract_eq_iff.2 ⟨by push_cast; nlinarith [hk.1, hk.2], by push_cast; nlinarith [hk.1, hk.2], ⟨n - k, by push_cast; ring⟩⟩
  exact ⟨by linarith, by rw [hfr]; push_cast; nlinarith [hk.1, hk.2]⟩

private lemma hL : Measurable L := Real.measurable_log.div_const _
private lemma meas_atom (T : ℕ) (a : ℤ) : MeasurableSet (atom T a) :=
  (measurableSet_lt measurable_const measurable_id).inter (measurableSet_eq_fun (hL.const_mul _).floor measurable_const)
private lemma meas_D (θ q i : ℕ) : MeasurableSet (Dset θ q i) :=
  (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_eq_fun hL.floor measurable_const).inter
      (measurableSet_eq_fun (hL.const_mul _).floor (measurable_from_top.comp (hL.const_mul _).floor)))
private lemma meas_B (θ q : ℕ) : MeasurableSet (Bset θ q) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt (measurable_fract.comp ((hL.const_mul _).add_const _)) measurable_const)

private lemma cmp_vol (T : ℕ) {X Y : Set ℝ} (hY : MeasurableSet Y) (hX : X ⊆ Ioi 0) {c : ENNReal}
    (h : ∀ a : ℤ, volume (X ∩ atom T a) ≤ c * volume (Y ∩ atom T a)) : volume X ≤ c * volume Y := calc
  volume X ≤ volume (⋃ a, X ∩ atom T a) := measure_mono fun x hx => mem_iUnion.2 ⟨⌊(T : ℝ) * L x⌋, hx, hX hx, rfl⟩
  _ ≤ ∑' a, volume (X ∩ atom T a) := measure_iUnion_le _
  _ ≤ ∑' a, c * volume (Y ∩ atom T a) := ENNReal.tsum_le_tsum h
  _ = c * volume (⋃ a, Y ∩ atom T a) := by
    rw [ENNReal.tsum_mul_left, measure_iUnion (fun a b hab => disjoint_left.2 fun x h1 h2 => hab (h1.2.2.symm.trans h2.2.2))
      fun a => hY.inter (meas_atom T a)]
  _ ≤ c * volume Y := by gcongr; exact iUnion_subset fun _ => inter_subset_left

private lemma volE (u w : ℝ) (k l : ℕ) :
    volume {x | 0 < x ∧ u + k * w ≤ L x ∧ L x < u + l * w} =
      ENNReal.ofReal (2 ^ u * ((2 : ℝ) ^ w) ^ l - 2 ^ u * ((2 : ℝ) ^ w) ^ k) := by
  have pw (n : ℕ) : (2 : ℝ) ^ (u + n * w) = 2 ^ u * ((2 : ℝ) ^ w) ^ n := by
    rw [Real.rpow_add two_pos, mul_comm (n : ℝ) w, Real.rpow_mul_natCast (by norm_num)]
  have heq : {x | 0 < x ∧ u + k * w ≤ L x ∧ L x < u + l * w} = Ico ((2 : ℝ) ^ (u + k * w)) ((2 : ℝ) ^ (u + l * w)) := by
    ext x; simp only [mem_setOf_eq, mem_Ico]
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨(Real.le_logb_iff_rpow_le (by norm_num) h0).1 h1, (Real.logb_lt_iff_lt_rpow (by norm_num) h0).1 h2⟩,
      fun ⟨h1, h2⟩ => by
        have h0 : 0 < x := (Real.rpow_pos_of_pos two_pos _).trans_le h1
        exact ⟨h0, (Real.le_logb_iff_rpow_le (by norm_num) h0).2 h1, (Real.logb_lt_iff_lt_rpow (by norm_num) h0).2 h2⟩⟩
  rw [heq, Real.volume_Ico, pw, pw]

private lemma atom_eq {T q : ℕ} (hT : 0 < T) (hq : 0 < q) (a : ℤ) :
    atom T a = {x | 0 < x ∧ (a : ℝ) / T + (0 : ℕ) * (1 / ((q : ℝ) * T)) ≤ L x ∧
      L x < (a : ℝ) / T + (q : ℕ) * (1 / ((q : ℝ) * T))} := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  ext x; simp only [atom, mem_setOf_eq, Nat.cast_zero, zero_mul, add_zero]
  rw [show (a : ℝ) / T + (q : ℕ) * (1 / ((q : ℝ) * T)) = (a + 1) / T by field_simp,
    Int.floor_eq_iff, div_le_iff₀ hTR, lt_div_iff₀ hTR, mul_comm (L x)]

private lemma mu_bds {T q : ℕ} (hT : 0 < T) (hq : 0 < q) :
    1 ≤ (2 : ℝ) ^ (1 / ((q : ℝ) * T)) ∧ ((2 : ℝ) ^ (1 / ((q : ℝ) * T))) ^ q ≤ 2 := by
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast (by norm_num), show 1 / ((q : ℝ) * T) * q = 1 / T by field_simp]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith)).2 hTR)).trans_eq (Real.rpow_one 2)

private lemma atomB {T q : ℕ} (hT : 0 < T) (hq : 3 ≤ q) (a : ℤ) :
    volume (Bset T q ∩ atom T a) ≤ ENNReal.ofReal (5 / (q : ℝ)) * volume (atom T a) := by
  have hq0 : 0 < q := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨p, hp⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hpR : (q : ℝ) = p + 1 := by rw [hp]; push_cast; rfl
  obtain ⟨hμ1, hμ2⟩ := mu_bds hT hq0
  set w : ℝ := 1 / ((q : ℝ) * T); set u : ℝ := (a : ℝ) / T; set μ : ℝ := (2 : ℝ) ^ w; set c : ℝ := (2 : ℝ) ^ u
  have hc0 : 0 < c := Real.rpow_pos_of_pos two_pos _
  have hTu : (T : ℝ) * u = a := by dsimp [u]; field_simp
  have hTw : (T : ℝ) * w = 1 / q := by dsimp [w]; field_simp
  have hsub : Bset T q ∩ atom T a ⊆
      {x | 0 < x ∧ u + (0 : ℕ) * w ≤ L x ∧ L x < u + (2 : ℕ) * w} ∪
      {x | 0 < x ∧ u + (p : ℕ) * w ≤ L x ∧ L x < u + (q : ℕ) * w} := by
    rintro x ⟨⟨hx0, hB⟩, hA⟩; rw [atom_eq hT hq0] at hA; obtain ⟨-, h1, h2⟩ := hA
    by_cases h : L x < u + (2 : ℕ) * w
    · exact Or.inl ⟨hx0, h1, h⟩
    · refine Or.inr ⟨hx0, ?_, h2⟩; by_contra hcon; rw [not_lt] at h; rw [not_le] at hcon
      have k1 : (a : ℝ) + 2 / q ≤ T * L x := (show (T : ℝ) * (u + (2 : ℕ) * w) = a + 2 / q by rw [mul_add, hTu, mul_left_comm, hTw]; push_cast; ring) ▸ mul_le_mul_of_nonneg_left h hTR.le
      have k2 : (T : ℝ) * L x < a + p / q := (show (T : ℝ) * (u + (p : ℕ) * w) = a + p / q by rw [mul_add, hTu, mul_left_comm, hTw]; ring) ▸ mul_lt_mul_of_pos_left hcon hTR
      have hfr : Int.fract ((T : ℝ) * L x + 1 / q) = (T : ℝ) * L x + 1 / q - a :=
        Int.fract_eq_iff.2 ⟨by linarith [show (0 : ℝ) < 2 / q by positivity, show (0 : ℝ) < 1 / q by positivity],
          by linarith [show (p : ℝ) / q + 1 / q = 1 by rw [hpR]; field_simp], ⟨a, by ring⟩⟩
      rw [hfr] at hB
      have : (3 : ℝ) / q = 2 / q + 1 / q := by ring
      linarith
  have hp1 : (1 : ℝ) ≤ μ ^ p := one_le_pow₀ hμ1; have hμq : μ ^ q = μ ^ p * μ := by rw [hp, pow_succ]
  have hbern : 1 + (q : ℝ) * (μ - 1) ≤ μ ^ q := by simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ μ - 1) q
  have n1 : (0 : ℝ) ≤ c * μ ^ 2 - c * μ ^ 0 := by nlinarith [one_le_pow₀ (n := 2) hμ1]
  have n2 : (0 : ℝ) ≤ c * μ ^ q - c * μ ^ p := by rw [hμq]; nlinarith
  have I1 : c * μ ^ 2 - c * μ ^ 0 + (c * μ ^ q - c * μ ^ p) ≤ 5 / (q : ℝ) * (c * μ ^ q - c * μ ^ 0) := by
    have s2 : c * (μ - 1) * (μ + 1 + μ ^ p) ≤ c * (μ - 1) * 5 :=
      mul_le_mul_of_nonneg_left (by rw [hμq] at hμ2; nlinarith) (mul_nonneg hc0.le (by linarith))
    have s4 := mul_le_mul_of_nonneg_left (show (q : ℝ) * (μ - 1) ≤ μ ^ q - 1 by linarith) (by positivity : 0 ≤ c * (5 / (q : ℝ)))
    rw [show c * μ ^ 2 - c * μ ^ 0 + (c * μ ^ q - c * μ ^ p) = c * (μ - 1) * (μ + 1 + μ ^ p) by rw [hμq]; ring,
      show 5 / (q : ℝ) * (c * μ ^ q - c * μ ^ 0) = c * (5 / (q : ℝ)) * (μ ^ q - 1) by ring]
    linarith [show c * (μ - 1) * 5 = c * (5 / (q : ℝ)) * ((q : ℝ) * (μ - 1)) by field_simp]
  calc volume (Bset T q ∩ atom T a) ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (c * μ ^ 2 - c * μ ^ 0 + (c * μ ^ q - c * μ ^ p)) := by rw [volE, volE, ENNReal.ofReal_add n1 n2]
    _ ≤ ENNReal.ofReal (5 / (q : ℝ) * (c * μ ^ q - c * μ ^ 0)) := ENNReal.ofReal_le_ofReal I1
    _ = ENNReal.ofReal (5 / (q : ℝ)) * volume (atom T a) := by rw [ENNReal.ofReal_mul (by positivity), atom_eq hT hq0 a, volE]

private lemma floors {T K : ℕ} (hK : 0 < K) {x : ℝ} {a : ℤ} (r : ℝ) (hr : r * K = (T : ℝ) * L x) (hxa : ⌊(T : ℝ) * L x⌋ = a) :
    ⌊r⌋ = a / (K : ℤ) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [show r = (T : ℝ) * L x / (K : ℕ) by rw [← hr]; field_simp, Int.floor_div_natCast, hxa]

private lemma lem_c {θ q i T Q : ℕ} (hθ : 0 < θ) (hq : 0 < q) (hT : 0 < T) (hQ : 3 ≤ Q) (hdvd : θ * q ∣ T) :
    volume (Dset θ q i ∩ Bset T Q) ≤ ENNReal.ofReal (5 / (Q : ℝ)) * volume (Dset θ q i) := by
  obtain ⟨K, hK⟩ := hdvd
  have hK0 : 0 < K := by rcases Nat.eq_zero_or_pos K with rfl | h; omega; exact h
  have hTR : (T : ℝ) = θ * q * K := by rw [hK]; push_cast; ring
  refine cmp_vol T (meas_D θ q i) (fun _ hx => hx.1.1) fun a => ?_
  have fl (x : ℝ) (hxa : ⌊(T : ℝ) * L x⌋ = a) :=
    And.intro (floors hT (L x) (by ring) hxa)
      (And.intro (floors hK0 (((q : ℝ) * θ) * L x) (by rw [hTR]; ring) hxa)
        (floors (Nat.mul_pos hq hK0) ((θ : ℝ) * L x) (by rw [hTR]; push_cast; ring) hxa))
  by_cases hP : a / (T : ℤ) = i ∧ a / (K : ℤ) = (q : ℤ) * (a / ((q * K : ℕ) : ℤ))
  · have hsub : atom T a ⊆ Dset θ q i := fun x ⟨hx0, hxa⟩ => by
      obtain ⟨f1, f2, f3⟩ := fl x hxa; exact ⟨hx0, f1 ▸ hP.1, f2 ▸ f3 ▸ hP.2⟩
    exact (measure_mono (fun _ hx => ⟨hx.1.2, hx.2⟩ : Dset θ q i ∩ Bset T Q ∩ atom T a ⊆ Bset T Q ∩ atom T a)).trans
      ((atomB hT hQ a).trans_eq (by rw [inter_eq_right.2 hsub]))
  · have hemp : Dset θ q i ∩ Bset T Q ∩ atom T a = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
      rcases hx with ⟨⟨⟨_, d1, d2⟩, _⟩, _, hxa⟩
      obtain ⟨f1, f2, f3⟩ := fl x hxa; exact hP ⟨f1 ▸ d1, f2 ▸ f3 ▸ d2⟩
    simp [hemp]

private lemma volX (i : ℕ) : volume {x : ℝ | 0 < x ∧ ⌊L x⌋ = (i : ℤ)} = ENNReal.ofReal ((2 : ℝ) ^ i) := by
  have heq : {x : ℝ | 0 < x ∧ ⌊L x⌋ = (i : ℤ)} = {x | 0 < x ∧ (i : ℝ) + (0 : ℕ) * 1 ≤ L x ∧ L x < (i : ℝ) + (1 : ℕ) * 1} := by
    ext x; simp only [mem_setOf_eq, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]; rw [Int.floor_eq_iff]; simp
  rw [heq, volE]; congr 1; rw [Real.rpow_natCast]; simp; ring

private lemma lem_b {θ q i : ℕ} (hθ : 0 < θ) (hq : 0 < q) :
    ENNReal.ofReal ((2 : ℝ) ^ i) ≤ ENNReal.ofReal (2 * (q : ℝ)) * volume (Dset θ q i) := by
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← volX i]; refine cmp_vol θ (meas_D θ q i) (fun _ hx => hx.1) fun a => ?_
  by_cases ha : a / (θ : ℤ) = i
  · obtain ⟨hμ1, hμ2⟩ := mu_bds hθ hq
    set w : ℝ := 1 / ((q : ℝ) * θ); set u : ℝ := (a : ℝ) / θ; set μ : ℝ := (2 : ℝ) ^ w; set c : ℝ := (2 : ℝ) ^ u
    have hc0 : 0 < c := Real.rpow_pos_of_pos two_pos _
    have hTu : (θ : ℝ) * u = a := by dsimp [u]; field_simp
    have hTw : (θ : ℝ) * w = 1 / q := by dsimp [w]; field_simp
    have hsub : {x | 0 < x ∧ u + (0 : ℕ) * w ≤ L x ∧ L x < u + (1 : ℕ) * w} ⊆ Dset θ q i ∩ atom θ a := by
      rintro x ⟨hx0, h1, h2⟩
      have k1 : (a : ℝ) ≤ θ * L x := (show (θ : ℝ) * (u + (0 : ℕ) * w) = a by rw [mul_add, hTu]; simp) ▸ mul_le_mul_of_nonneg_left h1 hθR.le
      have k2 : (θ : ℝ) * L x < a + 1 / q := (show (θ : ℝ) * (u + (1 : ℕ) * w) = a + 1 / q by rw [mul_add, hTu, mul_left_comm, hTw]; simp) ▸ mul_lt_mul_of_pos_left h2 hθR
      have hxa : ⌊(θ : ℝ) * L x⌋ = a := Int.floor_eq_iff.2 ⟨k1, by linarith [(div_le_one hqR).2 (by exact_mod_cast hq : (1 : ℝ) ≤ q)]⟩
      refine ⟨⟨hx0, floors hθ (L x) (by ring) hxa ▸ ha, ?_⟩, hx0, hxa⟩
      rw [hxa, Int.floor_eq_iff]; push_cast
      have : (q : ℝ) * (1 / q) = 1 := by field_simp
      constructor <;> nlinarith
    have hgeo : ∀ n : ℕ, μ ^ n - 1 ≤ n * μ ^ n * (μ - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have h1 : (1 : ℝ) ≤ μ ^ n := one_le_pow₀ hμ1
        have h2 : (0 : ℝ) ≤ (n : ℝ) * μ ^ n * (μ - 1) := mul_nonneg (by positivity) (by linarith)
        push_cast; rw [pow_succ]
        nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ μ - 1), mul_nonneg (by linarith : (0 : ℝ) ≤ μ ^ n) (by linarith : (0 : ℝ) ≤ μ - 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ μ ^ n) (by linarith : (0 : ℝ) ≤ μ - 1)) (by linarith : (0 : ℝ) ≤ μ - 1)]
    have I2 : c * μ ^ q - c * μ ^ 0 ≤ 2 * (q : ℝ) * (c * μ ^ 1 - c * μ ^ 0) := by
      have s1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2 hqR.le) (by linarith : 0 ≤ μ - 1)
      have s2 := mul_le_mul_of_nonneg_left ((hgeo q).trans s1) hc0.le; linarith
    calc volume ({x : ℝ | 0 < x ∧ ⌊L x⌋ = (i : ℤ)} ∩ atom θ a) ≤ volume (atom θ a) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (c * μ ^ q - c * μ ^ 0) := by rw [atom_eq hθ hq a, volE]
      _ ≤ ENNReal.ofReal (2 * (q : ℝ) * (c * μ ^ 1 - c * μ ^ 0)) := ENNReal.ofReal_le_ofReal I2
      _ = ENNReal.ofReal (2 * (q : ℝ)) * volume {x | 0 < x ∧ u + (0 : ℕ) * w ≤ L x ∧ L x < u + (1 : ℕ) * w} := by rw [ENNReal.ofReal_mul (by positivity), volE]
      _ ≤ ENNReal.ofReal (2 * (q : ℝ)) * volume (Dset θ q i ∩ atom θ a) := by gcongr
  · have hemp : {x : ℝ | 0 < x ∧ ⌊L x⌋ = (i : ℤ)} ∩ atom θ a = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨⟨_, d1⟩, _, hxa⟩ => ha (floors hθ (L x) (by ring) hxa ▸ d1)
    simp [hemp]

private def qq (i : ℕ) : ℕ := 2 ^ (i + 4)
private lemma qq_pos (i : ℕ) : 0 < qq i := by unfold qq; positivity
private lemma qq_three (i : ℕ) : 3 ≤ qq i := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ i + 4); unfold qq; omega

private noncomputable def th : ℕ → ℕ
  | 0 => Classical.choose (dirichlet (2 ^ 1) 1 one_pos (qq 0) (qq_pos 0))
  | j + 1 => if h : 0 < th j * qq j then Classical.choose (dirichlet (2 ^ (j + 2)) (th j * qq j) h (qq (j + 1)) (qq_pos (j + 1))) else 1

private lemma th_pos : ∀ j, 0 < th j
  | 0 => (Classical.choose_spec (dirichlet (2 ^ 1) 1 one_pos (qq 0) (qq_pos 0))).1
  | j + 1 => by rw [th]; split_ifs with h; exact (Classical.choose_spec (dirichlet (2 ^ (j + 2)) _ h (qq (j + 1)) (qq_pos (j + 1)))).1; exact one_pos

private lemma th_F1 : ∀ j, F1 (th j) (qq j) (2 ^ (j + 1))
  | 0 => (Classical.choose_spec (dirichlet (2 ^ 1) 1 one_pos (qq 0) (qq_pos 0))).2.2
  | j + 1 => by
    have h := Nat.mul_pos (th_pos j) (qq_pos j); rw [th, dif_pos h]
    exact (Classical.choose_spec (dirichlet (2 ^ (j + 2)) _ h (qq (j + 1)) (qq_pos (j + 1)))).2.2

private lemma th_dvd (j : ℕ) : th j * qq j ∣ th (j + 1) := by
  have h := Nat.mul_pos (th_pos j) (qq_pos j); rw [th, dif_pos h]
  exact (Classical.choose_spec (dirichlet (2 ^ (j + 2)) _ h (qq (j + 1)) (qq_pos (j + 1)))).2.1

private lemma th_dvd_lt {i j : ℕ} (hij : i < j) : th i * qq i ∣ th j := by
  induction j, hij using Nat.le_induction with
  | base => exact th_dvd i
  | succ j _ ih => exact (ih.trans (Dvd.intro _ rfl)).trans (th_dvd j)

private def Uset (i : ℕ) : Set ℝ := ⋃ j, ⋃ (_ : i < j), Bset (th j) (qq j)
private def Sset (i : ℕ) : Set ℝ := Dset (th i) (qq i) i \ Uset i

private lemma vol_S (i : ℕ) : ENNReal.ofReal (3 / 256) ≤ volume (Sset i) := by
  set D := Dset (th i) (qq i) i
  have hDfin : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (volX i ▸ measure_mono (fun _ hx => ⟨hx.1, hx.2.1⟩ : D ⊆ {x : ℝ | 0 < x ∧ ⌊L x⌋ = (i : ℤ)}))
  have hSfin : volume (Sset i) ≠ ⊤ := ne_top_of_le_ne_top hDfin (measure_mono diff_subset)
  have hse : ∑' j : ℕ, ENNReal.ofReal (5 / ((qq j : ℕ) : ℝ)) = ENNReal.ofReal (5 / 8) := by
    have hf : (fun j : ℕ => 5 / ((qq j : ℕ) : ℝ)) = fun j : ℕ => 5 / 16 * (1 / 2 : ℝ) ^ j :=
      funext fun j => by unfold qq; push_cast; rw [pow_add, one_div_pow]; field_simp; norm_num
    have hs : HasSum (fun j : ℕ => 5 / 16 * (1 / 2 : ℝ) ^ j) (5 / 16 * 2) := hasSum_geometric_two.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hf ▸ hs.summable), hf, hs.tsum_eq]; norm_num
  have hU : volume (D ∩ Uset i) ≤ ENNReal.ofReal (5 / 8) * volume D := calc
    volume (D ∩ Uset i) = volume (⋃ j, D ∩ ⋃ (_ : i < j), Bset (th j) (qq j)) := by rw [Uset, inter_iUnion]
    _ ≤ ∑' j, volume (D ∩ ⋃ (_ : i < j), Bset (th j) (qq j)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (5 / ((qq j : ℕ) : ℝ)) * volume D := ENNReal.tsum_le_tsum fun j => by
      by_cases hij : i < j
      · simp only [hij, iUnion_true]; exact lem_c (th_pos i) (qq_pos i) (th_pos j) (qq_three j) (th_dvd_lt hij)
      · simp [hij]
    _ = ENNReal.ofReal (5 / 8) * volume D := by rw [ENNReal.tsum_mul_right, hse]
  have h1 : volume D ≤ volume (Sset i) + volume (D ∩ Uset i) :=
    (measure_mono fun x hx => by by_cases hxu : x ∈ Uset i; exact Or.inr ⟨hx, hxu⟩; exact Or.inl ⟨hx, hxu⟩).trans (measure_union_le _ _)
  set d := (volume D).toReal; set s := (volume (Sset i)).toReal
  have ed : volume D = ENNReal.ofReal d := (ENNReal.ofReal_toReal hDfin).symm
  have es : volume (Sset i) = ENNReal.ofReal s := (ENNReal.ofReal_toReal hSfin).symm
  have r1 : d ≤ s + 5 / 8 * d := by
    have h3 : volume D ≤ volume (Sset i) + ENNReal.ofReal (5 / 8) * volume D := h1.trans (by gcongr)
    rw [ed, es, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have r2 : (2 : ℝ) ^ i ≤ 2 * ((qq i : ℕ) : ℝ) * d := by
    have h2 := lem_b (i := i) (th_pos i) (qq_pos i); rw [ed, ← ENNReal.ofReal_mul (by positivity)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have r3 : (1 : ℝ) / 32 ≤ d := by
    rw [show 2 * ((qq i : ℕ) : ℝ) = 32 * (2 : ℝ) ^ i by unfold qq; push_cast; rw [pow_add]; ring] at r2
    linarith [le_of_mul_le_mul_left (by linarith : (2 : ℝ) ^ i * 1 ≤ 2 ^ i * (32 * d)) (by positivity : (0 : ℝ) < 2 ^ i)]
  rw [es]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem OMA.solution : type_of% @Erdos1195.erdos_1195.variants.exists_set := by
  have meas_S (i : ℕ) : MeasurableSet (Sset i) := (meas_D _ _ _).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => meas_B _ _)
  refine ⟨⋃ i, Sset i, MeasurableSet.iUnion meas_S, fun _ hx => (mem_iUnion.1 hx).choose_spec.1.1, ?_, ?_⟩
  · have hdisj : Pairwise (Function.onFun Disjoint Sset) := fun a b hab => disjoint_left.2 fun _ h1 h2 =>
      hab (by exact_mod_cast h1.1.2.1.symm.trans h2.1.2.1)
    rw [measure_iUnion hdisj meas_S, eq_top_iff]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := ENNReal.ofReal (3 / 256)) (by simp)).symm.trans_le (ENNReal.tsum_le_tsum vol_S)
  · intro x hx y hy hxy z hz
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx; obtain ⟨j, hyj⟩ := mem_iUnion.1 hy
    have hy0 : 0 < y := hyj.1.1
    have hy1 : 1 ≤ y := by
      have hfl := Int.floor_le (L y); rw [hyj.1.2.1] at hfl
      have : (0 : ℝ) ≤ L y := by linarith [(by positivity : (0 : ℝ) ≤ ((j : ℤ) : ℝ))]
      simpa using (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hy0).1 this
    have hxz : x = z * y := by rw [← hz]; field_simp
    have hz0 : (0 : ℝ) < z := by by_contra h; rw [not_lt] at h; linarith [mul_nonpos_of_nonpos_of_nonneg h hy0.le, hxi.1.1]
    have hz1 : 1 ≤ z := by exact_mod_cast hz0
    have hyB : y ∈ Bset (th i) (qq i) := key_d (qq_three i) (th_F1 i) hy1 (m := z.toNat) (by omega)
      (by rw [show ((z.toNat : ℕ) : ℝ) = z by exact_mod_cast Int.toNat_of_nonneg (by omega), ← hxz]; exact hxi.1)
    have hji : ¬ j < i := fun hji => hyj.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hji, hyB⟩⟩)
    rcases eq_or_lt_of_le hz1 with rfl | h
    · exact hxy (by simpa using hxz)
    · have hL : L x = L z + L y := hxz ▸ Real.logb_mul (by positivity) (by positivity)
      have hLz : (1 : ℝ) ≤ L z := (Real.le_logb_iff_rpow_le (by norm_num) hz0).2 (by simpa using (by exact_mod_cast h : (2 : ℝ) ≤ z))
      have hfl := Int.floor_le_floor (show L y + 1 ≤ L x by linarith)
      rw [Int.floor_add_one, hxi.1.2.1, hyj.1.2.1] at hfl; omega
