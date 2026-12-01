import OMAReductions.R_oeis_a220272_R1

/-!
# A220272, reduction R1, hypothesis H1: the range 3..1000

The conjecture states that every n > 2 can be written as n = x^2 + y with
x > 0, y > 0 and 2 * x * y - 1 prime. The reduction `R1` by @prathameshnium
splits it into the range 2 < n ≤ 1000 (hypothesis H1, proved here) and the
tail n > 1000 (hypothesis H2, the open conjecture).

For each n with 3 ≤ n ≤ 1000 a witness x (with y := n - x^2) is supplied,
verified by the kernel via bounded trial division (`pl`, odd divisors up to
153, valid since the largest tested value is 22111 < 153 ^ 2). The witnesses
are packed in base 32 in the decimal literal below (digit i = witness x for
n = 3 + i, little-endian).
-/

namespace OMA.A220272h1

def pl : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [pl] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pB (x : ℕ) : Bool := Nat.blt 2 x && Nat.blt 0 (x % 2) && pl 75 x 3

theorem pB_sound {x : ℕ} (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.and_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
  by_contra hp
  have h2 := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
  have hd := Nat.minFac_dvd x
  have hodd : x.minFac % 2 = 1 := by
    rcases h2.eq_two_or_odd with h3 | h3
    · rw [h3] at hd; omega
    · exact h3
  rcases Nat.eq_or_lt_of_le h2.two_le with h3 | h3
  · omega
  · exact pl_sound _ _ _ h.2 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => (let x := N % 32; 0 < x && x * x < n && pB (2 * x * (n - x * x) - 1)) && go c (N / 32) (n + 1)

theorem goS : ∀ c N n, go c N n = true → ∀ i < c, ∃ x y, 0 < x ∧ 0 < y ∧ n + i = x * x + y ∧
    pB (2 * x * y - 1) = true := by
  intro c
  induction c with
  | zero => intro _ _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · refine ⟨N % 32, n - N % 32 * (N % 32), h.1.1.1, by omega, ?_, h.1.2⟩
      have hx2 := h.1.1.2
      omega
    · obtain ⟨x, y, h1, h2, h3, h4⟩ := ih _ _ h.2 i (by omega)
      exact ⟨x, y, h1, h2, by omega, h4⟩

set_option maxRecDepth 100000 in
theorem hgo : go 998 4719229844691495637547778526727215952163781994696085435131241712327237062672213291955135195724780408727728483337007181147921239457848641950750224885743620421158559619174079495277566944983180492063429504905031466382229641955574625581009772982488112047759466253973833672500272484405372362281072461101421253863289505321699868396222516528702375642873428361779551811641979984724787227257388889732901990242642992745693928646511785844935776855940064648727016196041613964387754298909402658643951797818876741534761408239540044319287493777857403227642009163317472119594512545176251566939043963778972981423275255831393650225027592919375290087494505658627424608873973833843628019199990788483794895657292097299760097923204656075992751356782921876516357117003346451956792207624677544437181177331023511519032244189510037880078875361606803583472842134135438862563280035332537581097197990058359583778882412078121218336892565430267977975476048706565388332509206980138363110191258292766652426417828207022591581289009270690714203621240166316270472546371948180608693234620451779155859754377574276987602933090723323051287653501796685846728855999101522293755915543018254301160802675100277571741799780928694793504371112456677487929486790843879397725142566814941754712672119043391236355714235707499668141329661043296673540368274099035782714240177594136482400814292328836118393426232249963640761314110935717333103454412202929823712316218633217006487889578356844364205988223293346763502253283793779432723136964517496726668510241 3 = true := by decide +kernel

end OMA.A220272h1

theorem OMA.solution : OMA.R_oeis_a220272_R1.H1 := by
  intro n h1 h2
  obtain ⟨x, y, hx, hy, hsum, hp⟩ := OMA.A220272h1.goS _ _ _ OMA.A220272h1.hgo (n - 3) (by omega)
  refine ⟨x, y, hx, hy, ?_, OMA.A220272h1.pB_sound hp⟩
  rw [show 3 + (n - 3) = n by omega] at hsum
  rw [Nat.pow_two]
  exact hsum