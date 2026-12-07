import FormalConjectures.GreensOpenProblems.«38»

/-! The 367 words are from the Appendix of Polak and Schrijver, New lower bound on the Shannon capacity of C₇ from circular graphs, Information Processing Letters 143 (2019). -/

namespace C7Seed

-- Polak and Schrijver, IPL 143 (2019), Appendix. Decimal digits give coordinates,
-- read from right to left, so a missing leading zero is retained by the decoder.
def codes : List ℕ := [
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

def decode (n : ℕ) (i : Fin 5) : ZMod 7 := (n / 10^i.val % 10 : ℕ)

def separated (x y : Fin 5 → ZMod 7) : Prop :=
  ∃ i, x i - y i ∉ ({-1,0,1} : Finset (ZMod 7))

lemma symm7 : ∀ a b : ZMod 7, a - b ∉ ({-1,0,1} : Finset (ZMod 7)) →
    b - a ∉ ({-1,0,1} : Finset (ZMod 7)) := by decide

instance : Std.Symm separated := ⟨fun _ _ ⟨i,hi⟩ => ⟨i, symm7 _ _ hi⟩⟩

def words := codes.map decode

-- Decimal digits a, b < 10 are far apart mod 7 iff (a - b - 2) mod 7 < 4.
abbrev far (x y : ℕ) : Prop := ∃ i < 5, (x / 10^i % 10 + 12 - y / 10^i % 10) % 7 < 4

theorem digit_sound : ∀ a b : Fin 10, (a.1 + 12 - b.1) % 7 < 4 →
    (a.1 : ZMod 7) - b.1 ∉ ({-1,0,1} : Finset (ZMod 7)) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem checked : words.Pairwise separated :=
  (by decide +kernel : codes.Pairwise far).map decode fun x y ⟨i, hi, h⟩ =>
    ⟨⟨i, hi⟩, digit_sound ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ h⟩

lemma certificate_of_list (xs : List (Fin 5 → ZMod 7))
    (hpair : xs.Pairwise separated) (hlen : xs.length = 367) : 367 ∈ Green38.ValidCardinalities 5 := by
  refine ⟨xs.toFinset, ?_, (List.toFinset_card_of_nodup (hpair.imp fun ⟨i,hi⟩ he =>
    hi (by simp [he]))).trans hlen⟩
  rintro _ h c
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.1 h
  by_contra h
  obtain ⟨i,hi⟩ := hpair.forall (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy) (sub_ne_zero.1 h)
  exact hi (c i)

set_option maxRecDepth 8000 in
lemma certificate : 367 ∈ Green38.ValidCardinalities 5 :=
  certificate_of_list words checked (by rw [words, List.length_map]; rfl)

end C7Seed

namespace C7Amplify

open Green38

lemma valid_product {a b m n : ℕ} (ha : a ∈ ValidCardinalities m)
    (hb : b ∈ ValidCardinalities n) : a * b ∈ ValidCardinalities (m+n) := by
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  refine ⟨(A ×ˢ B).map (Fin.appendEquiv m n).toEmbedding, ?_, by simp⟩
  rintro _ hz c
  obtain ⟨_, hv, _, hw, rfl⟩ := Finset.mem_sub.1 hz
  obtain ⟨⟨x,y⟩, h, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨⟨x',y'⟩, h', rfl⟩ := Finset.mem_map.1 hw
  simp only [Finset.mem_product] at h h'
  obtain rfl : x = x' := sub_eq_zero.1 (hA _ (Finset.sub_mem_sub h.1 h'.1) fun i => by
    simpa using c (Fin.castAdd n i))
  obtain rfl : y = y' := sub_eq_zero.1 (hB _ (Finset.sub_mem_sub h.2 h'.2) fun i => by
    simpa using c (Fin.natAdd m i))
  exact sub_self _

lemma one_valid (n : ℕ) : 1 ∈ ValidCardinalities n :=
  ⟨{0}, fun _ h _ => by simpa using h, by simp⟩

lemma powers_valid {a d : ℕ} (ha : a ∈ ValidCardinalities d) (k : ℕ) :
    a^k ∈ ValidCardinalities (d*k) := by
  induction k with
  | zero => simpa using one_valid 0
  | succ k ih => simpa [Nat.mul_succ, pow_succ] using valid_product ih ha

end C7Amplify

open Green38 C7Amplify in
theorem OMA.solution : type_of% @Green38.green_38.variants.best_lower := by
  rintro ε ⟨h0, h1⟩
  have hC : 1 ≤ C₁ := Real.one_le_rpow (by norm_num) (by norm_num)
  have h5 : C₁^5 = 367 := Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 367) (by decide : 5 ≠ 0)
  have hp : 0 < C₁ := by linarith
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) hp.le)
    ((div_lt_one hp).2 (by linarith : C₁ - ε < C₁))).eventually_lt_const (by norm_num : (0:ℝ) < 367⁻¹)] with n hn
  rw [div_pow, div_lt_iff₀ (pow_pos hp n)] at hn
  have h := valid_product (powers_valid C7Seed.certificate (n/5)) (one_valid (n%5))
  rw [mul_one, Nat.div_add_mod] at h
  have : C₁^n ≤ C₁^(5*(n/5)+5) := pow_le_pow_right₀ hC (by omega)
  rw [pow_add, pow_mul, h5] at this
  calc (C₁-ε)^n ≤ (367:ℝ)^(n/5) := by linarith
    _ ≤ (sSup (ValidCardinalities n) : ℕ) := by exact_mod_cast le_csSup green_38.test_bound_above h
