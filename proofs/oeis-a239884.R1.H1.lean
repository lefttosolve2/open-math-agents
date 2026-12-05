import OMAReductions.R_oeis_a239884_R1

namespace PiPiSquare

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else td n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h m hm hmm hdvd
    unfold td at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hm hm
      omega
    · split at h
      · simp at h
      · rename_i hne
        rcases Nat.eq_or_lt_of_le hm with rfl | hl
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hl hmm hdvd

theorem td_complete (n : ℕ) (hn : n.Prime) : ∀ f d : ℕ, 2 ≤ d → d ≤ n → n < f + d → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _ h1 h2; omega
  | succ f ih =>
    intro d hd hdn hf
    unfold td
    split
    · rfl
    · rename_i hlt
      have hdlt : d < n := by
        rcases Nat.eq_or_lt_of_le hdn with rfl | h
        · exact absurd (Nat.le_mul_self d) (by
            intro _
            have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
            omega)
        · exact h
      split
      · rename_i hz
        have := (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hz)
        omega
      · exact ih (d + 1) (by omega) hdlt (by omega)

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.1
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hs => td_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  refine ⟨isP_sound n, fun h => ?_⟩
  unfold isP
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true h.two_le, td_complete n h n 2 le_rfl h.two_le (by omega)⟩

def run (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => g s
  | d + 1, s => run g d s && run g d (s + 2 ^ d)

theorem run_spec (g : ℕ → Bool) : ∀ d s : ℕ, run g d s = true → ∀ x, s ≤ x → x < s + 2 ^ d → g x = true := by
  intro d
  induction d with
  | zero =>
    intro s h x h1 h2
    have : x = s := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro s h x h1 h2
    unfold run at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x < s + 2 ^ d
    · exact ih s h.1 x h1 hx
    · refine ih (s + 2 ^ d) h.2 x (by omega) ?_
      rw [pow_succ] at h2
      omega

def cnt : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | d + 1, x => if x = 0 then 0 else cnt d (x % 2 ^ (2 ^ d)) + cnt d (x >>> (2 ^ d))

theorem cnt_spec : ∀ d x : ℕ, cnt d x = ((Finset.range (2 ^ d)).filter (fun i => x.testBit i = true)).card := by
  intro d
  induction d with
  | zero =>
    intro x
    rw [pow_zero, Finset.range_one, Finset.filter_singleton]
    unfold cnt
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  | succ d ih =>
    intro x
    unfold cnt
    split
    · rename_i h
      simp [h]
    · rw [ih, ih, pow_succ, mul_two, Finset.range_add, Finset.filter_union,
        Finset.card_union_of_disjoint, Finset.filter_map, Finset.card_map]
      · congr 1
        · congr 1
          apply Finset.filter_congr
          intro i hi
          rw [Finset.mem_range] at hi
          rw [Nat.testBit_mod_two_pow]
          simp [hi]
        · congr 1
          apply Finset.filter_congr
          intro i _
          rw [Nat.testBit_shiftRight]
          simp [addLeftEmbedding_apply]
      · apply Finset.disjoint_filter_filter
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [Finset.mem_range] at ha
        rw [Finset.mem_map] at hb
        obtain ⟨b, _, rfl⟩ := hb
        rw [addLeftEmbedding_apply] at ha
        omega

def mask : ℕ := 0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 100000 in
theorem mask_ok : run (fun i => mask.testBit i == isP i) 13 0 = true := by decide +kernel

def pc (n : ℕ) : ℕ := cnt 13 (mask % 2 ^ (n + 1))

theorem count_aux (x n : ℕ) (hn : n < 8192) (key : ∀ i < 8192, (x.testBit i = true ↔ i.Prime)) :
    Nat.primeCounting n = cnt 13 (x % 2 ^ (n + 1)) := by
  rw [cnt_spec, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i < 2 ^ 13 := by norm_num; omega
    exact ⟨hi, h1, (key i (by omega)).2 h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, (key i (by omega)).1 h2⟩

theorem pc_spec (n : ℕ) (hn : n < 8192) : Nat.primeCounting n = pc n := by
  refine count_aux mask n hn (fun i hi => ?_)
  have := run_spec _ 13 0 mask_ok i (Nat.zero_le _) (by norm_num; omega)
  rw [beq_iff_eq] at this
  rw [this, isP_iff]

def sq (x : ℕ) : Bool := (List.range (x + 1)).any (fun s => s * s == x)

def ok (n : ℕ) : Bool := decide (n < 1) || decide (70 < n) ||
  (List.range (n + 1)).any (fun k => decide (1 ≤ k) && sq (pc (pc (k * n))))

set_option maxRecDepth 100000 in
theorem table : run ok 7 0 = true := by decide +kernel

end PiPiSquare

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hn h1
  have h := PiPiSquare.run_spec _ 7 0 PiPiSquare.table n (Nat.zero_le _) (by omega)
  unfold PiPiSquare.ok PiPiSquare.sq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with (h | h) | ⟨k, hk, h0, s, _, hs⟩
  · omega
  · omega
  · have e1 : k * n < 8192 := lt_of_le_of_lt (Nat.mul_le_mul (show k ≤ 70 by omega) hn) (by decide)
    have e2 : PiPiSquare.pc (k * n) < 8192 := by
      rw [← PiPiSquare.pc_spec _ e1]
      refine lt_of_le_of_lt ?_ e1
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      have : (Finset.range (k * n + 1)).filter Nat.Prime ⊆ Finset.Ioc 0 (k * n) := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_Ioc]
        exact ⟨hx.2.pos, by omega⟩
      simpa using Finset.card_le_card this
    refine ⟨k, h0, by omega, s, ?_⟩
    rw [PiPiSquare.pc_spec _ e1, PiPiSquare.pc_spec _ e2]
    exact hs.symm
