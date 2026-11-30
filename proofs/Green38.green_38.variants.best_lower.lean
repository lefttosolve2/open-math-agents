import FormalConjectures.GreensOpenProblems.«38»

/-! The 367 words are from the Appendix of Polak and Schrijver, IPL 143 (2019). -/

section
open Green38 Filter
open scoped Pointwise Topology

private def codes : List ℕ := [
    2020, 2112, 2204, 2306, 2461, 2553, 3645, 3040, 3032, 3124, 3226, 3311,
    3403, 14144, 14231, 14323, 14415, 14510, 15602, 15064, 15166, 15251, 15343, 15430,
    15522, 16614, 16016, 16101, 16263, 16355, 16450, 16542, 10636, 10021, 10113, 10205,
    10300, 10462, 10554, 11656, 11041, 11033, 11125, 11220, 11312, 11404, 11506, 12661,
    12053, 12145, 12240, 12232, 12324, 12426, 12511, 13603, 13065, 13160, 13252, 13344,
    13446, 13431, 24010, 24102, 24264, 24366, 24451, 24543, 25630, 25022, 25114, 25216,
    25301, 25463, 25555, 26650, 26042, 26034, 26136, 26221, 26313, 26405, 26500, 20662,
    20054, 20156, 20241, 20233, 20325, 20420, 20512, 21604, 21006, 21161, 21253, 21345,
    21440, 21432, 22626, 22011, 22103, 22265, 22360, 22452, 22544, 23631, 23023, 23115,
    23210, 23302, 23464, 23566, 34130, 34222, 34314, 34416, 34501, 35663, 35055, 35150,
    35242, 35234, 35336, 35421, 35513, 36605, 36000, 36162, 36254, 36356, 36441, 36433,
    30620, 30012, 30104, 30206, 30361, 30453, 30545, 31632, 31024, 31126, 31211, 31303,
    31465, 31560, 32652, 32044, 32131, 32223, 32315, 32410, 32502, 33664, 33066, 33151,
    33243, 33235, 33330, 33422, 44616, 44001, 44163, 44255, 44350, 44442, 44434, 44536,
    45621, 45013, 45105, 45200, 45362, 45454, 45556, 46633, 46025, 46120, 46212, 46304,
    46406, 46561, 40653, 40045, 40132, 40224, 40326, 40411, 40503, 41665, 41060, 41152,
    41244, 41331, 41423, 41515, 42610, 42002, 42164, 42266, 42351, 42443, 42435, 43622,
    43014, 43116, 43201, 43363, 43455, 43550, 54634, 54036, 54121, 54213, 54305, 54400,
    54562, 55654, 55056, 55141, 55133, 55225, 55320, 55412, 55504, 56606, 56061, 56153,
    56245, 56332, 56424, 56526, 50611, 50003, 50165, 50260, 50352, 50444, 51623, 51015,
    51110, 51202, 51364, 51551, 52643, 52635, 52030, 52122, 52214, 53655, 53134, 64332,
    64424, 64526, 65611, 65003, 65260, 65352, 65444, 65546, 66623, 66110, 66202, 66364,
    66466, 66551, 60643, 60645, 60030, 60122, 60214, 60316, 60401, 60563, 61050, 61142,
    61134, 61236, 61321, 61413, 62600, 62062, 62154, 62256, 62341, 62333, 62520, 63612,
    63004, 63106, 63261, 63353, 63445, 63540, 64532, 4026, 4111, 4203, 4460, 4552,
    5644, 5031, 5123, 5310, 5402, 5564, 6666, 6051, 6143, 6230, 6322, 6414,
    6516, 601, 63, 155, 250, 342, 334, 436, 1613, 1100, 1262, 1354,
    1456, 1541, 2625, 521, 1005, 2533, 3565, 4052, 4365, 4624, 4660, 5046,
    5225, 10534, 14246, 15435, 22524, 24615, 24651, 32046, 34035, 34043, 36525, 40040,
    41246, 42530, 43514, 45641, 50531, 51456, 52400, 52563, 53050, 53142, 53320, 53412,
    56340, 61505, 62425, 64154, 64340, 65105, 66025]

private def decode (n : ℕ) (i : Fin 5) : ZMod 7 := ((n / 10 ^ i.val) % 10 : ℕ)
private def sep (x y : Fin 5 → ZMod 7) : Prop := ∃ i : Fin 5, x i - y i ∉ ({-1, 0, 1} : Finset (ZMod 7))
private instance : Std.Symm sep := ⟨fun _ _ ⟨i, hi⟩ =>
  ⟨i, (by decide : ∀ a b : ZMod 7, a - b ∉ ({-1, 0, 1} : Finset (ZMod 7)) → b - a ∉ ({-1, 0, 1} : Finset (ZMod 7))) _ _ hi⟩⟩

private def far (x y : ℕ) : Bool :=
  (List.finRange 5).any fun i => let d := (x / 10 ^ i.val % 10 + 7 - y / 10 ^ i.val % 10) % 7; 2 ≤ d && d ≤ 5

private def valid : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (far x) && valid xs

private theorem dsound : ∀ a b : Fin 10, (let d := (a.val + 7 - b.val) % 7; 2 ≤ d && d ≤ 5) = true →
    ((a.val : ZMod 7) - (b.val : ZMod 7)) ∉ ({-1, 0, 1} : Finset (ZMod 7)) := by decide +kernel

private lemma vsound : ∀ xs, valid xs = true → (xs.map decode).Pairwise sep
  | [], _ => by simp
  | x :: xs, h => by
    have hx : xs.all (far x) = true ∧ valid xs = true := by simpa [valid] using h
    refine List.pairwise_cons.mpr ⟨fun v hv => ?_, vsound xs hx.2⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx.1 y hy)
    exact ⟨i, dsound ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ hi⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (codes.map decode).Pairwise sep := vsound codes (by decide +kernel)

private lemma vprod {a b m n : ℕ} (ha : a ∈ ValidCardinalities m) (hb : b ∈ ValidCardinalities n) :
    a * b ∈ ValidCardinalities (m + n) := by
  classical
  obtain ⟨A, hA, rfl⟩ := ha; obtain ⟨B, hB, rfl⟩ := hb
  let pair : ((Fin m → ZMod 7) × (Fin n → ZMod 7)) ↪ (Fin (m + n) → ZMod 7) :=
    ⟨fun p => Fin.append p.1 p.2, fun ⟨x, y⟩ ⟨x', y'⟩ eq => Prod.ext
      (funext fun i => by simpa using congrFun eq (Fin.castAdd n i))
      (funext fun i => by simpa using congrFun eq (Fin.natAdd m i))⟩
  refine ⟨(A ×ˢ B).map pair, fun z hz close => ?_, by simp⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_sub.mp hz
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.mp hv; obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy; obtain ⟨hx', hy'⟩ := Finset.mem_product.mp hxy'
  change ∀ i, Fin.append x y i - Fin.append x' y' i ∈ ({-1, 0, 1} : Finset (ZMod 7)) at close
  have e₁ : x = x' := sub_eq_zero.mp <| hA (x - x') (Finset.mem_sub.mpr ⟨x, hx, x', hx', rfl⟩) fun i => by
    simpa only [Fin.append_left, Pi.sub_apply] using close (Fin.castAdd n i)
  have e₂ : y = y' := sub_eq_zero.mp <| hB (y - y') (Finset.mem_sub.mpr ⟨y, hy, y', hy', rfl⟩) fun i => by
    simpa only [Fin.append_right, Pi.sub_apply] using close (Fin.natAdd m i)
  subst x' y'; exact sub_self _

private lemma cert_of_list (xs : List (Fin 5 → ZMod 7)) (hp : xs.Pairwise sep) (hl : xs.length = 367) :
    367 ∈ ValidCardinalities 5 := by
  have hn : xs.Nodup := hp.imp fun ⟨i, hi⟩ he => hi (by simp [he])
  refine ⟨xs.toFinset, fun d hd hclose => ?_, (List.toFinset_card_of_nodup hn).trans hl⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hd
  by_cases h : x = y; · simp [h]
  obtain ⟨i, hi⟩ := hp.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) h
  exact (hi (hclose i)).elim

set_option maxRecDepth 8000 in
private lemma seed_valid : 367 ∈ ValidCardinalities 5 :=
  cert_of_list (codes.map decode) checked (by rw [List.length_map]; rfl)

theorem OMA.solution : type_of% @Green38.green_38.variants.best_lower := by
  have hone (n : ℕ) : 1 ∈ ValidCardinalities n := ⟨{0}, fun _ hz _ => by simpa using hz, by simp⟩
  have hpow (k : ℕ) : 367 ^ k ∈ ValidCardinalities (5 * k) := by
    induction k with
    | zero => simpa using hone 0
    | succ k ih => rw [Nat.mul_succ, pow_succ]; exact vprod ih seed_valid
  intro ε hε
  have hC : 1 ≤ C₁ := Real.one_le_rpow (by norm_num) (by norm_num)
  have hCa : C₁ ^ 5 = (367 : ℝ) := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hCp : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.mpr hε.2.le) hCp.le)
    ((div_lt_one hCp).mpr (sub_lt_self _ hε.1))
  filter_upwards [lim.eventually_lt_const (inv_pos.mpr (by norm_num : (0 : ℝ) < 367))] with n hn
  have hpad : (367 : ℝ) ^ (n / 5) ≤ LargestAdmissibleCardinality n := by
    have h := vprod (hpow (n / 5)) (hone (n % 5)); rw [mul_one, Nat.div_add_mod] at h
    change _ ≤ ((sSup (ValidCardinalities n) : ℕ) : ℝ)
    exact_mod_cast le_csSup green_38.test_bound_above h
  have hp : C₁ ^ n ≤ (367 : ℝ) ^ (n / 5) * 367 :=
    (pow_le_pow_right₀ hC (by omega : n ≤ 5 * (n / 5) + 5)).trans_eq (by rw [pow_add, pow_mul, hCa])
  have small := mul_le_mul_of_nonneg_right hn.le (pow_pos hCp n).le
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hCp.ne')] at small
  exact (small.trans <| (mul_le_mul_of_nonneg_left hp (by norm_num)).trans_eq (by field_simp)).trans hpad

end
