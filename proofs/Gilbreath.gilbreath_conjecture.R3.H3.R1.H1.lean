import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3_H3_R1
import Mathlib

namespace OMA.Step_Gilbreath_gilbreath_conjecture_R3_H3_R1_H1

namespace PC

def C : Nat := 334416455284831066504923239846275852489477822008347063435918729251843743278241910876651850822786992283405975759335774121419352567694246030245864358544579881971005996420308460601362711305227106854912553709447042130255969337954107518778055637046692520179046373585053722700449722098606777758937769558118620040170778337609519461131674

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0) && noDiv n fuel (d + 1)

theorem noDiv_spec (n : ℕ) : ∀ fuel d : ℕ, noDiv n fuel d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDiv] at h
  | succ fuel ih =>
    intro d h m hdm hmn hdiv
    unfold noDiv at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt' hmn hdiv

/-- A sound Boolean primality test. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem isPrimeB_spec {n : ℕ} (h : isPrimeB n = true) : Nat.Prime n := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hd⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hne : n ≠ 1 := by omega
  have hmin := (Nat.minFac_prime hne).two_le
  exact noDiv_spec n n 2 hd (Nat.minFac n) hmin (by nlinarith) (Nat.minFac_dvd n)

/-- `m` has a divisor in `[d, d + fuel)` strictly between `1` and `m`. -/
def hasDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (decide (2 ≤ d) && decide (d < m) && m % d == 0) || hasDiv m f (d + 1)

theorem hasDiv_spec (m : ℕ) : ∀ f d : ℕ, hasDiv m f d = true → ¬ Nat.Prime m := by
  intro f
  induction f with
  | zero => intro d h; simp [hasDiv] at h
  | succ f ih =>
    intro d h hp
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h2, hlt⟩, hmod⟩ | h
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact ih (d + 1) h hp

/-- Every `m` in `[s, s + c)` is not prime. -/
def allComp (s : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => hasDiv (s + c) 100 2 && allComp s c

theorem allComp_spec (s : ℕ) : ∀ c : ℕ, allComp s c = true → ∀ m, s ≤ m → m < s + c → ¬ Nat.Prime m := by
  intro c
  induction c with
  | zero => intro _ m h1 h2; omega
  | succ c ih =>
    intro h m h1 h2
    simp only [allComp, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (s + c) with hlt | hge
    · exact ih h.2 m h1 hlt
    · have : m = s + c := by omega
      subst this
      exact hasDiv_spec _ _ _ h.1

/-- Consecutive primes: `q` is prime, `q < q'`, and nothing strictly between is prime. -/
def chainB : List ℕ → Bool
  | [] => true
  | [q] => isPrimeB q
  | q :: q' :: rest => isPrimeB q && decide (q < q') && allComp (q + 1) (q' - q - 1) &&
      chainB (q' :: rest)

theorem count_step {q q' : ℕ} (hq : Nat.Prime q) (hlt : q < q')
    (hgap : ∀ m, q + 1 ≤ m → m < q' → ¬ Nat.Prime m) :
    Nat.count Nat.Prime q' = Nat.count Nat.Prime q + 1 := by
  have key : ∀ t, t ≤ q' - q - 1 → Nat.count Nat.Prime (q + 1 + t) = Nat.count Nat.Prime q + 1 := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.add_zero, Nat.count_succ, if_pos hq]
    | succ t ih =>
      intro ht
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hgap _ (by omega) (by omega)), ih (by omega)]
  have := key (q' - q - 1) le_rfl
  rwa [show q + 1 + (q' - q - 1) = q' by omega] at this

theorem chainB_spec : ∀ (l : List ℕ) (q i : ℕ), chainB (q :: l) = true → Nat.count Nat.Prime q = i →
    ∀ j < l.length + 1, Nat.Prime ((q :: l).getD j 0) ∧
      Nat.count Nat.Prime ((q :: l).getD j 0) = i + j := by
  intro l
  induction l with
  | nil =>
    intro q i h hc j hj
    have : j = 0 := by simp at hj; omega
    subst this
    exact ⟨isPrimeB_spec (by simpa [chainB] using h), by simpa using hc⟩
  | cons q' rest ih =>
    intro q i h hc j hj
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hlt⟩, hgap⟩, hrest⟩ := h
    have hqp := isPrimeB_spec hp
    have hc' : Nat.count Nat.Prime q' = i + 1 := by
      rw [count_step hqp hlt (fun m h1 h2 => allComp_spec _ _ hgap m h1 (by omega)), hc]
    rcases j with _ | j
    · exact ⟨hqp, by simpa using hc⟩
    · have := ih q' (i + 1) hrest hc' j (by simp at hj ⊢; omega)
      simp only [List.getD_cons_succ]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

-- The first primes

/-- The primes up to `3581`, the `500`-th prime (counting from `0`). -/
def L : List ℕ := (List.range 8784).filter isPrimeB

theorem L_chain : chainB L = true ∧ L.length = 1095 ∧ L.getD 0 0 = 2 := by decide +kernel

theorem nth_eq (j : ℕ) (hj : j ≤ 1094) : Nat.nth Nat.Prime j = L.getD j 0 := by
  obtain ⟨hch, hlen, h0⟩ := L_chain
  have hc2 : Nat.count Nat.Prime 2 = 0 := by decide
  cases hL : L with
  | nil => rw [hL] at hlen; simp at hlen
  | cons q rest =>
    rw [hL] at hch hlen h0
    simp only [List.getD_cons_zero] at h0
    subst h0
    obtain ⟨hp, hc⟩ := chainB_spec rest 2 0 hch hc2 j (by simp at hlen; omega)
    rw [Nat.zero_add] at hc
    conv_lhs => rw [← hc]
    exact Nat.nth_count hp

theorem C_bits : ∀ j < 1095, Nat.testBit C j = decide (L.getD j 0 % 4 = 3) := by decide +kernel

theorem C_spec : ∀ j < 1095, Nat.testBit C j = decide (Nat.nth Nat.Prime j % 4 = 3) := by
  intro j hj
  rw [nth_eq j (by omega)]
  exact C_bits j hj

end PC

namespace BR
open Finset

def nxt (b L : Nat) : Nat := (b ^^^ (b >>> 1)) &&& (2 ^ (L - 1) - 1)
def noRun (b L : Nat) : Bool :=
  let z := (2 ^ L - 1) ^^^ b
  let w := z &&& (z >>> 1)
  let w := w &&& (w >>> 2)
  let w := w &&& (w >>> 4)
  let w := w &&& (w >>> 8)
  let w := w &&& (w >>> 16)
  let w := w &&& (w >>> 32)
  let w := w &&& (w >>> 3)
  w == 0
def go : Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _ => true
  | f + 1, k, b, L => (decide (k < 100) || noRun b L) && go f (k + 1) (nxt b L) (L - 1)

/-- r-fold iterate, L decreasing by one each step (as in `go`). -/
def iterB : Nat → Nat → Nat → Nat
  | 0, b, _ => b
  | r + 1, b, L => iterB r (nxt b L) (L - 1)

theorem nxt_testBit (b L i : Nat) (h : i + 1 < L) :
    Nat.testBit (nxt b L) i = xor (Nat.testBit b i) (Nat.testBit b (i + 1)) := by
  have : i < L - 1 := by omega
  simp [nxt, this, Nat.add_comm 1 i]

lemma pascal_sum (f : ℕ → ℕ) (r : ℕ) :
    ∑ m ∈ range (r + 2), (r + 1).choose m * f m =
      ∑ m ∈ range (r + 1), r.choose m * f m + ∑ m ∈ range (r + 1), r.choose m * f (m + 1) := by
  rw [Finset.sum_range_succ' _ (r + 1)]
  have hs : ∑ m ∈ range (r + 1), (r + 1).choose (m + 1) * f (m + 1) =
      ∑ m ∈ range (r + 1), r.choose m * f (m + 1) +
        ∑ m ∈ range (r + 1), r.choose (m + 1) * f (m + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [Nat.choose_succ_succ, add_mul])
  rw [hs, Nat.choose_zero_right]
  have h2 : ∑ m ∈ range (r + 1), r.choose (m + 1) * f (m + 1) + 1 * f 0 =
      ∑ m ∈ range (r + 1), r.choose m * f m := by
    rw [Finset.sum_range_succ (fun m => r.choose (m + 1) * f (m + 1)), Nat.choose_succ_self,
      Finset.sum_range_succ' (fun m => r.choose m * f m)]
    simp
  omega

lemma sum_mod_congr (s : Finset ℕ) (g h : ℕ → ℕ) (H : ∀ m ∈ s, g m % 2 = h m % 2) :
    (∑ m ∈ s, g m) % 2 = (∑ m ∈ s, h m) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl H, ← Finset.sum_nat_mod]

lemma iterB_mod (r : ℕ) : ∀ (b L i : ℕ), i + r < L →
    (if Nat.testBit (iterB r b L) i then 1 else 0) % 2 =
      (∑ m ∈ range (r + 1), r.choose m * (if Nat.testBit b (i + m) then 1 else 0)) % 2 := by
  induction r with
  | zero =>
    intro b L i _
    rcases Bool.eq_false_or_eq_true (b.testBit i) with h | h <;> simp [iterB, h]
  | succ r ih =>
    intro b L i h
    rw [iterB, ih (nxt b L) (L - 1) i (by omega),
      pascal_sum (fun m => if Nat.testBit b (i + m) then 1 else 0) r, ← Finset.sum_add_distrib]
    apply sum_mod_congr
    intro m hm
    rw [Finset.mem_range] at hm
    rw [nxt_testBit b L (i + m) (by omega), show i + (m + 1) = i + m + 1 by omega]
    cases Nat.testBit b (i + m) <;> cases Nat.testBit b (i + m + 1) <;> simp <;> omega

theorem iterB_testBit (b L r i : ℕ) (h : i + r < L) :
    Nat.testBit (iterB r b L) i = decide
      ((∑ m ∈ range (r + 1), r.choose m * (if Nat.testBit b (i + m) then 1 else 0)) % 2 = 1) := by
  have := iterB_mod r b L i h
  rw [← this]
  cases Nat.testBit (iterB r b L) i <;> simp

lemma win_step (w s n : ℕ) (hs : s ≤ n) (P : ℕ → Prop)
    (H : ∀ a, (∀ t < n, P (a + t)) → Nat.testBit w a = true) :
    ∀ a, (∀ t < n + s, P (a + t)) → Nat.testBit (w &&& (w >>> s)) a = true := by
  intro a ha
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  refine ⟨H a (fun t ht => ha t (by omega)), H (s + a) (fun t ht => ?_)⟩
  have := ha (s + t) (by omega)
  rwa [show a + (s + t) = s + a + t by omega] at this

theorem noRun_spec (b L : ℕ) (hb : noRun b L = true) :
    ∀ a, a + 67 ≤ L → ∃ t < 67, Nat.testBit b (a + t) = true := by
  intro a ha
  by_contra hc
  push Not at hc
  set z := (2 ^ L - 1) ^^^ b with hz
  let P : ℕ → Prop := fun k => Nat.testBit z k = true
  have hP : ∀ t < 67, P (a + t) := by
    intro t ht
    simp only [P, hz, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have := hc t ht
    simp_all
    omega
  have H1 : ∀ a, (∀ t < 1, P (a + t)) → Nat.testBit z a = true := by
    intro a h; simpa [P] using h 0 (by omega)
  have H2 := win_step z 1 1 le_rfl P H1
  have H4 := win_step _ 2 2 le_rfl P H2
  have H8 := win_step _ 4 4 le_rfl P H4
  have H16 := win_step _ 8 8 le_rfl P H8
  have H32 := win_step _ 16 16 le_rfl P H16
  have H64 := win_step _ 32 32 le_rfl P H32
  have H67 := win_step _ 3 64 (by norm_num) P H64
  have key := H67 a hP
  simp only [noRun, beq_iff_eq] at hb
  rw [← hz] at hb
  rw [hb] at key
  simp at key

theorem go_spec (f : ℕ) : ∀ k b L, go f k b L = true →
    ∀ s < f, 100 ≤ k + s → noRun (iterB s b L) (L - s) = true := by
  induction f with
  | zero => intro k b L _ s hs; omega
  | succ f ih =>
    intro k b L h s hs hk
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases s with
    | zero =>
      simp only [iterB, Nat.sub_zero]
      rcases h1 with h1 | h1
      · omega
      · exact h1
    | succ s =>
      have := ih (k + 1) (nxt b L) (L - 1) h2 s (by omega) (by omega)
      simpa [iterB, Nat.sub_sub, Nat.add_comm 1 s] using this

/-- Combined: every row s ≥ 100 (k = 0) of the iterate has no 67-run of zeros. -/
theorem go_rows (f b L : ℕ) (h : go f 0 b L = true) (s : ℕ) (hs : s < f) (hk : 100 ≤ s) :
    ∀ a, a + 67 ≤ L - s → ∃ t < 67, Nat.testBit (iterB s b L) (a + t) = true :=
  noRun_spec _ _ (go_spec f 0 b L h s hs (by omega))


theorem chk : go 1024 0 PC.C 1095 = true := by decide +kernel

end BR

open Finset in
theorem sol : ∀ r a : ℕ, 100 ≤ r → 1 ≤ a → a + r < 1024 →
    ∃ t, t < Nat.sqrt (Nat.sqrt (a + r)) + 64 ∧
      (∑ m ∈ Finset.range (r + 1), Nat.choose r m * (Nat.nth Nat.Prime (a + t + m) % 4 / 2)) % 2 = 1 := by
  intro r a hr ha hs
  obtain ⟨t, ht, hbit⟩ := BR.go_rows 1024 PC.C 1095 BR.chk r (by omega) hr a (by omega)
  have h9 : 9 ≤ Nat.sqrt (a + r) := Nat.le_sqrt.mpr (by omega)
  have h3 : 3 ≤ Nat.sqrt (Nat.sqrt (a + r)) := Nat.le_sqrt.mpr (by omega)
  refine ⟨t, by omega, ?_⟩
  rw [BR.iterB_testBit PC.C 1095 r (a + t) (by omega), decide_eq_true_eq] at hbit
  refine Eq.trans ?_ hbit
  congr 1
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  congr 1
  rw [PC.C_spec (a + t + m) (by omega)]
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hgt : 2 < Nat.nth Nat.Prime (a + t + m) := by
    have := hsm (show 0 < a + t + m by omega)
    rwa [Nat.nth_prime_zero_eq_two] at this
  have hp : Nat.Prime (Nat.nth Nat.Prime (a + t + m)) := Nat.prime_nth_prime _
  have hodd := hp.eq_one_or_self_of_dvd 2
  have h2 : Nat.nth Nat.Prime (a + t + m) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (Nat.nth Nat.Prime (a + t + m)) with h | h
    · have := hodd (Nat.dvd_of_mod_eq_zero h); omega
    · exact h
  by_cases h4 : Nat.nth Nat.Prime (a + t + m) % 4 = 3
  · simp only [h4, decide_true, if_true]
  · rw [if_neg (by simpa using h4)]
    omega

end OMA.Step_Gilbreath_gilbreath_conjecture_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R3_H3_R1.H1 :=
  OMA.Step_Gilbreath_gilbreath_conjecture_R3_H3_R1_H1.sol
