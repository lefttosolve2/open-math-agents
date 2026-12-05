import OMAReductions.R_oeis_a223893_R1

namespace OMA.A223893H1

def PMASK : ℕ := 159085582874019712269820766380
def PPRIM : ℕ := 2305567963945518424753102147331756070

def isP (p : ℕ) : Bool :=
  if p ≤ 100 then (PMASK >>> p) &&& 1 == 1
  else decide (p < 10201) && (Nat.gcd p PPRIM == 1)

theorem mask_spec : ∀ p < 101, ((PMASK >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem prim_spec : ∀ r < 101, (PMASK >>> r) &&& 1 = 1 → PPRIM % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : (PMASK >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [mask_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isP_prime (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  split_ifs at h with hp
  · exact (small_prime_iff p hp).mp (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr100 : p.minFac ≤ 100 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
      omega
    have hrP : p.minFac ∣ PPRIM :=
      Nat.dvd_of_mod_eq_zero (prim_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [h.2] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

def DATA : ℕ := 0xc5030000c700c1050000c500c10300c10200bf030000c100b50b0000bf00b30bb5050300b507b3050300b505a3130300b50300b50200b3030000b500ad070000b300ad05a7070300ad0300ad0200a7070000ad00a705a3050300a70300a70200a3050000a700a30300a302009d070000a3009d05970703009d03009d0200970700009d0097058b0d03009703009702009503000097008b0b00009500890b8b0503008b07890503008b057f0d03008b03008b0200890300008b0083070000890083057f0503008303008302007f05000083007f03007f02006d1300007f00710d6d0d0300710b710703006d0d7105030071076d07030071056d0503007103007102006d05000071006d03006d02006b0300006d00670500006b006703006702006503000067006105000065006103006102004f130000610059074f0d030059055307030059030059020053070000590053054f0503005303005302004f05000053004f03004f0200490700004f004905430703004903004902004703000049004305000047004303004302003d07000043003d052b1303003d03003d02003b0300003d00350700003b0035052f0703003503003502002f07000035002f052b0503002f03002f02002b0500002f002b03002b0200290300002b002505000029002503002502001f07000025001f05130d03001f03001f02001d0300001f00170700001d001705130503001703001702001305000017001303001302001103000013000d05000011000d03000d02000b0300000d00070500000b000703000702000503000007

def checkOne (n w : ℕ) : Bool :=
  let p1 := w &&& 255
  let p2 := (w >>> 8) &&& 255
  let p3 := (w >>> 16) &&& 255
  if p2 == 0 then isP p1 && (p1 == n)
  else if p3 == 0 then isP p1 && isP p2 && decide (p1 < p2) && (p1 + p2 == n)
  else isP p1 && isP p2 && isP p3 && decide (p1 < p2) && decide (p2 < p3) && (p1 + p2 + p3 == n)

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    checkOne n (data &&& 16777215) && checkAll c (n + 1) (data >>> 24)

theorem checkAll_ok : checkAll 194 7 DATA = true := by decide +kernel

theorem checkOne_sound (n w : ℕ) (hc : checkOne n w = true) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  unfold checkOne at hc
  dsimp only at hc
  set p1 := w &&& 255
  set p2 := (w >>> 8) &&& 255
  set p3 := (w >>> 16) &&& 255
  by_cases h2 : p2 = 0
  · have h2b : (p2 == 0) = true := beq_iff_eq.mpr h2
    rw [h2b] at hc
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨{p1}, by simp, ?_, by simp [hc.2]⟩
    intro p hp; simp only [Finset.mem_singleton] at hp; subst hp; exact isP_prime _ hc.1
  · have h2b : (p2 == 0) = false := beq_false_of_ne h2
    rw [h2b] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    by_cases h3 : p3 = 0
    · have h3b : (p3 == 0) = true := beq_iff_eq.mpr h3
      rw [h3b] at hc
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hne : p1 ≠ p2 := by omega
      refine ⟨{p1, p2}, ?_, ?_, ?_⟩
      · rw [Finset.card_pair hne]; decide
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact isP_prime _ hc.1.1.1
        · exact isP_prime _ hc.1.1.2
      · rw [Finset.sum_pair hne]; exact hc.2
    · have h3b : (p3 == 0) = false := beq_false_of_ne h3
      rw [h3b] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have h12 : p1 < p2 := hc.1.1.2
      have h23 : p2 < p3 := hc.1.2
      have h1_not : p1 ∉ ({p2, p3} : Finset ℕ) := by simp; omega
      have h23ne : p2 ≠ p3 := by omega
      refine ⟨{p1, p2, p3}, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem h1_not, Finset.card_pair h23ne]
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact isP_prime _ hc.1.1.1.1.1
        · exact isP_prime _ hc.1.1.1.1.2
        · exact isP_prime _ hc.1.1.1.2
      · rw [Finset.sum_insert h1_not, Finset.sum_pair h23ne]
        omega

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c →
      ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = m := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact checkOne_sound n _ hc.1
    · exact ih (n + 1) (data >>> 24) hc.2 m (by omega) (by omega)

end OMA.A223893H1

theorem OMA.solution : OMA.R_oeis_a223893_R1.H1 := by
  intro n hle h6
  exact OMA.A223893H1.checkAll_sound 194 7 OMA.A223893H1.DATA OMA.A223893H1.checkAll_ok n (by omega) (by omega)
