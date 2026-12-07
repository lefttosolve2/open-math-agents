import OMAStatements.S_oeis_a345680

namespace A345680

def g (n : ℕ) : ℤ := (((Nat.digits 10 n).map fun d => (d : ℤ) ^ 2).alternatingSum)
def delta (c d : ℕ) : ℕ := (g (c + d) - g c).natAbs
def F (n : ℕ) : ℕ := (g n).natAbs
def Good (T : Finset ℕ) : Prop := ∃ m : ℕ, ∀ x ∈ T, ∃ j : ℕ, F^[j] (m + x) = 0

lemma g_step (n : ℕ) : g n = ((n % 10 : ℕ) : ℤ) ^ 2 - g (n / 10) := by
  by_cases hn : n = 0
  · simp [hn, g, Nat.digits_zero]
  · unfold g; rw [Nat.digits_eq_cons_digits_div (by omega : 1 < 10) hn]; exact List.alternatingSum_cons _ _

lemma g_block (q r : ℕ) (hr : r < 100) :
    g (100 * q + r) = g q + ((r % 10 : ℕ) : ℤ) ^ 2 - ((r / 10 : ℕ) : ℤ) ^ 2 := by
  rw [g_step, g_step ((100 * q + r) / 10), show (100 * q + r) % 10 = r % 10 by omega,
    show ((100 * q + r) / 10) % 10 = r / 10 by omega, show (100 * q + r) / 10 / 10 = q by omega]; ring

lemma g_concat (p k x : ℕ) (hx : x < 100 ^ k) : g (p * 100 ^ k + x) = g p + g x := by
  induction k generalizing x with
  | zero =>
      have hx0 : x = 0 := by simpa using hx
      simp [hx0, g, Nat.digits_zero]
  | succ k ih =>
    have hx' : x / 100 < 100 ^ k := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_succ] using hx)
    have he : p * 100 ^ (k + 1) + x = 100 * (p * 100 ^ k + x / 100) + x % 100 := by
      rw [pow_succ]; calc p * (100 ^ k * 100) + x = (p * 100 ^ k) * 100 + x := by ring
        _ = 100 * (p * 100 ^ k + x / 100) + x % 100 := by omega
    rw [he, g_block _ _ (Nat.mod_lt _ (by omega)), ih _ hx']
    have htail := g_block (x / 100) (x % 100) (Nat.mod_lt x (by omega))
    rw [show 100 * (x / 100) + x % 100 = x by omega] at htail; rw [htail]; ring

lemma g_surj (z : ℤ) : ∃ p : ℕ, g p = z := by
  have hnat : ∀ n : ℕ, (∃ p, g p = (n : ℤ)) ∧ (∃ p, g p = -(n : ℤ)) := fun n => by
    induction n with
    | zero => exact ⟨⟨0, by simp [g, Nat.digits_zero]⟩, ⟨0, by simp [g, Nat.digits_zero]⟩⟩
    | succ n ih =>
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih
      exact ⟨⟨100 * p + 1, by rw [g_block p 1 (by omega), hp]; push_cast; norm_num⟩,
        ⟨100 * q + 10, by rw [g_block q 10 (by omega), hq]; push_cast; norm_num; ring⟩⟩
  cases z with
  | ofNat n => exact (hnat n).1
  | negSucc n => obtain ⟨p, hp⟩ := (hnat (n + 1)).2; exact ⟨p, by rw [hp]; rfl⟩

lemma pair_translate (a b c : ℕ) :
    ∃ s : ℕ, (g (a + s) - g (b + s)).natAbs = delta c (Nat.dist a b) := by
  let k := a + b + c + 1
  have hpow : a + b + c + 1 < 100 ^ k := Nat.lt_pow_self (by omega : 1 < 100)
  by_cases hab : a ≤ b
  · refine ⟨100 ^ k + c - a, ?_⟩
    rw [show a + (100 ^ k + c - a) = 1 * 100 ^ k + c by omega,
      show b + (100 ^ k + c - a) = 1 * 100 ^ k + (c + (b - a)) by omega,
      g_concat 1 k c (by omega), g_concat 1 k (c + (b - a)) (by omega), delta, Nat.dist_eq_sub_of_le hab,
      show g 1 + g c - (g 1 + g (c + (b - a))) = -(g (c + (b - a)) - g c) by ring, Int.natAbs_neg]
  · refine ⟨100 ^ k + c - b, ?_⟩
    rw [show a + (100 ^ k + c - b) = 1 * 100 ^ k + (c + (a - b)) by omega,
      show b + (100 ^ k + c - b) = 1 * 100 ^ k + c by omega,
      g_concat 1 k (c + (a - b)) (by omega), g_concat 1 k c (by omega), delta, Nat.dist_eq_sub_of_le_right (by omega)]
    congr 1; ring

lemma delta_contract {n : ℕ} (hn : 100 ≤ n) : delta 0 n < n := by
  have hlin : ∀ m, (g m).natAbs ≤ 9 * m := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m = 0
      · simp [hm, g]
      have hsq : (m % 10) ^ 2 ≤ 9 * (m % 10) := by
        simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_left (m % 10) (show m % 10 ≤ 9 by omega)
      have hrec := ih (m / 10) (Nat.div_lt_self (by omega) (by decide))
      have h1 : (g m).natAbs ≤ (m % 10) ^ 2 + (g (m / 10)).natAbs := by
        rw [g_step m]
        calc (((m % 10 : ℕ) : ℤ) ^ 2 - g (m / 10)).natAbs
            ≤ (((m % 10 : ℕ) : ℤ) ^ 2).natAbs + (g (m / 10)).natAbs := Int.natAbs_sub_le _ _
          _ = (m % 10) ^ 2 + (g (m / 10)).natAbs := by simp only [Int.natAbs_pow, Int.natAbs_natCast]
      omega
  have hblk : g n = (((n % 10 : ℕ) : ℤ) ^ 2 - ((n / 10 % 10 : ℕ) : ℤ) ^ 2) + g (n / 100) := by
    rw [g_step n, g_step (n / 10), Nat.div_div_eq_div_mul]; norm_num; ring
  have hb : ((((n % 10 : ℕ) : ℤ) ^ 2 - ((n / 10 % 10 : ℕ) : ℤ) ^ 2).natAbs : ℤ) ≤ 81 := by
    rw [Int.natCast_natAbs, abs_le]
    have h0 : ((n % 10 : ℕ) : ℤ) ≤ 9 := by omega
    have h1 : ((n / 10 % 10 : ℕ) : ℤ) ≤ 9 := by omega
    constructor <;> nlinarith
  have hbn : (((n % 10 : ℕ) : ℤ) ^ 2 - ((n / 10 % 10 : ℕ) : ℤ) ^ 2).natAbs ≤ 81 := by exact_mod_cast hb
  have hst : (g n).natAbs ≤ 81 + (g (n / 100)).natAbs := hblk ▸ (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right hbn _)
  have hrec := hlin (n / 100)
  have h0 : delta 0 n = (g n).natAbs := by simp [delta, g, Nat.digits_zero]
  omega

def mergeFirst (d : ℕ) : ℕ :=
  (#[0, 5, 5, 1, 1, 1, 1, 2, 0, 29, 50, 0, 2, 3, 0, 0, 0, 0, 1, 4, 50, 7, 0, 1, 4, 1, 1, 1, 2, 0, 10, 4, 4, 0, 1, 1, 2, 2, 0, 8, 10, 0, 3, 3, 0, 11, 2, 0, 0, 1, 10, 0, 2, 8, 3, 0, 0, 0, 1, 1, 10, 0, 2, 2, 7, 0, 0, 0, 1, 8, 20, 0, 2, 3, 0, 0, 0, 0, 0, 5, 0, 2, 3, 0, 0, 5, 4, 0, 0, 3, 290, 6, 0, 1, 1, 1, 1, 6, 4, 0] : Array ℕ).getD d 0

def mergeSecond (d : ℕ) : ℕ :=
  (#[0, 0, 30, 89, 30, 62, 158, 0, 14, 0, 0, 0, 0, 379, 89, 30, 62, 158, 23, 0, 30, 0, 0, 0, 0, 4, 0, 49, 40, 0, 89, 0, 0, 0, 89, 379, 998, 45, 0, 4, 30, 89, 0, 0, 0, 0, 0, 0, 158, 379, 62, 30, 40, 0, 89, 0, 0, 30, 0, 168, 158, 62, 30, 89, 403, 0, 0, 40, 0, 14, 0, 158, 168, 0, 0, 30, 40, 0, 89, 897, 14, 49, 158, 0, 158, 804, 403, 89, 0, 84, 0, 45, 0, 0, 67, 41, 0, 379, 0, 0] : Array ℕ).getD d 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma small_merge_check : ∀ d : Fin 100, delta (mergeSecond d) (delta (mergeFirst d) d) = 0 := by decide

lemma lt_hundred_pow_succ (x : ℕ) : x < 100 ^ (x + 1) :=
  Nat.lt_trans (Nat.lt_succ_self x) (Nat.lt_pow_self (by omega : 1 < 100))

lemma step_of_pair (T : Finset ℕ) (a b c : ℕ) (ha : a ∈ T) (hb : b ∈ T) :
    ∃ f : ℕ → ℕ, (Good (T.image f) → Good T) ∧ Nat.dist (f a) (f b) = delta c (Nat.dist a b) := by
  obtain ⟨s, hs⟩ := pair_translate a b c
  let C : ℤ := ∑ x ∈ T, (g (x + s)).natAbs
  have hC : ∀ x ∈ T, 0 ≤ C + g (x + s) := fun x hx => by
    have h1 : ((g (x + s)).natAbs : ℤ) ≤ C := by
      simpa [C, Nat.cast_sum] using (show ((g (x + s)).natAbs : ℤ) ≤ ((∑ y ∈ T, (g (y + s)).natAbs : ℕ) : ℤ) by
        exact_mod_cast Finset.single_le_sum (f := fun y => (g (y + s)).natAbs) (fun _ _ => Nat.zero_le _) hx)
    have h2 : -g (x + s) ≤ ((g (x + s)).natAbs : ℤ) := by simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -g (x + s))
    omega
  refine ⟨fun x => (C + g (x + s)).toNat, fun ⟨m, hm⟩ => ?_, ?_⟩
  · let k := T.sup (fun x => x + s) + 1
    obtain ⟨p, hp⟩ := g_surj ((m : ℤ) + C)
    refine ⟨p * 100 ^ k + s, fun x hx => ?_⟩
    have htail : x + s < 100 ^ k := lt_of_le_of_lt (Finset.le_sup (f := fun y : ℕ => y + s) hx) (lt_hundred_pow_succ _)
    have hf : F (p * 100 ^ k + s + x) = m + (C + g (x + s)).toNat := by
      unfold F
      rw [show p * 100 ^ k + s + x = p * 100 ^ k + (x + s) by omega, g_concat p k (x + s) htail, hp,
        show (m : ℤ) + C + g (x + s) = ((m + (C + g (x + s)).toNat : ℕ) : ℤ) by rw [Nat.cast_add, Int.toNat_of_nonneg (hC x hx)]; omega,
        Int.natAbs_natCast]
    obtain ⟨j, hj⟩ := hm _ (Finset.mem_image_of_mem _ hx)
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply, hf] using hj⟩
  · have ha' := Int.toNat_of_nonneg (hC a ha); have hb' := Int.toNat_of_nonneg (hC b hb)
    rw [← hs]; unfold Nat.dist; dsimp only
    generalize C = c at ha' hb' ⊢; generalize g (a + s) = x at ha' ⊢; generalize g (b + s) = y at hb' ⊢
    generalize (c + x).toNat = u at ha' ⊢; generalize (c + y).toNat = v at hb' ⊢
    by_cases h : x ≤ y
    · have h1 := Int.ofNat_natAbs_of_nonpos (show x - y ≤ 0 by omega)
      rw [Nat.sub_eq_zero_of_le (by omega : u ≤ v), zero_add]
      have : ((v - u : ℕ) : ℤ) = y - x := by rw [Nat.cast_sub (by omega : u ≤ v)]; omega
      omega
    · have h1 := Int.natAbs_of_nonneg (show 0 ≤ x - y by omega)
      rw [Nat.sub_eq_zero_of_le (by omega : v ≤ u), add_zero]
      have : ((u - v : ℕ) : ℤ) = x - y := by rw [Nat.cast_sub (by omega : v ≤ u)]; omega
      omega

lemma card_lt {T : Finset ℕ} {f : ℕ → ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (h : f a = f b) :
    (T.image f).card < T.card :=
  lt_of_le_of_ne Finset.card_image_le fun heq => hab ((Finset.card_image_iff.mp heq) ha hb h)

lemma all_good (T : Finset ℕ) : Good T := by
  classical
  have hred : ∀ d (T : Finset ℕ) (a b : ℕ), a ∈ T → b ∈ T → a ≠ b → Nat.dist a b = d →
      ∃ U : Finset ℕ, U.card < T.card ∧ (Good U → Good T) := fun d => by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro T a b ha hb hab hd
      by_cases hsm : d < 100
      · obtain ⟨f₁, hb₁, hd₁⟩ := step_of_pair T a b (mergeFirst d) ha hb
        obtain ⟨f₂, hb₂, hd₂⟩ := step_of_pair (T.image f₁) (f₁ a) (f₁ b) (mergeSecond d)
          (Finset.mem_image_of_mem f₁ ha) (Finset.mem_image_of_mem f₁ hb)
        have hsame : f₂ (f₁ a) = f₂ (f₁ b) :=
          Nat.eq_of_dist_eq_zero (by rw [hd₂, hd₁, hd]; exact small_merge_check ⟨d, hsm⟩)
        exact ⟨(T.image f₁).image f₂, by simpa only [Finset.image_image] using card_lt (f := f₂ ∘ f₁) ha hb hab hsame,
          fun h => hb₁ (hb₂ h)⟩
      · obtain ⟨f, hbk, hdi⟩ := step_of_pair T a b 0 ha hb
        by_cases hsame : f a = f b
        · exact ⟨T.image f, card_lt ha hb hab hsame, hbk⟩
        · have hlt : Nat.dist (f a) (f b) < d := by rw [hdi, hd]; exact delta_contract (by omega)
          obtain ⟨U, hU, hUb⟩ := ih _ hlt (T.image f) (f a) (f b) (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb) hsame rfl
          exact ⟨U, lt_of_lt_of_le hU Finset.card_image_le, fun h => hbk (hUb h)⟩
  have hcard : ∀ n (T : Finset ℕ), T.card = n → Good T := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hc
      rcases lt_trichotomy T.card 1 with h0 | h1 | hgt
      · have : T = ∅ := Finset.card_eq_zero.mp (by omega); exact ⟨0, by simp [this]⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨p, hp⟩ := g_surj (-g x)
        refine ⟨p * 100 ^ (x + 1), fun y hy => ⟨1, ?_⟩⟩
        rw [Finset.mem_singleton.mp hy]; show F (p * 100 ^ (x + 1) + x) = 0; unfold F; rw [g_concat p (x + 1) x (lt_hundred_pow_succ x), hp]; simp
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨U, hU, hbk⟩ := hred (Nat.dist a b) T a b ha hb hab rfl
        exact hbk (ih U.card (by omega) U rfl)
  exact hcard T.card T rfl

end A345680

theorem OMA.solution : type_of% @OMA.S_oeis_a345680.main := fun L => by
  obtain ⟨m, hm⟩ := A345680.all_good (Finset.range L)
  exact ⟨m, fun i hi => hm i (Finset.mem_range.mpr hi)⟩
