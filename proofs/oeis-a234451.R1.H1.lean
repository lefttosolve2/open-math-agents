import OMAReductions.R_oeis_a234451_R1
import Mathlib

namespace OMA.W

def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n (Nat.sqrt n + 2) 2

theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 (Nat.sqrt n + 2) 2 h.2 (fun m hm hlt => by omega)

end OMA.W

namespace OMA.W

/-- The witness table: each `n - 10` has `k | m << 6 | e << 14` in nineteen bits. -/
private def W : ℕ := 1181997693799724248320455238929330839751344598250388471983864748874730263879090348928197700919958950630968173115407614653111933988272348653172064740924856990806523234719436803995405831437567034577674162769992205404018295673596078465789009677665812225407384663245739602802531312097454376648502121457557595570109630038755062087306250553528037617978566803810877908437416011854134162886453049408388806224104361525012748199688512653042694018161920310347254803557305981938261336737213682163473057612000546036636687412960706810610683279153528151767735361305141488957236796716825858204834522457511459878012358395569163179738039476527650045344810090158495950273784875888546154902337029976138439999161902700854125852648583283947701700829601760183925061141072495954169347998849306252088458275539717022622526521661726003702663811890884595424720403392325639284908788223825728542034783130035131837868173172756891971936280052762690977545386407884201110839001812220025425320784361581872461583551115286208967588371231759463823583168384418659531659863436456836534656012900705873799024258822629273484657346892814533392009947822627478348009961435894243067896119200023354311107

private def kk (n : ℕ) : ℕ := W >>> (19 * (n - 10)) &&& 63

private def mm (n : ℕ) : ℕ := W >>> (19 * (n - 10) + 6) &&& 255

private def ee (n : ℕ) : ℕ := W >>> (19 * (n - 10) + 14) &&& 31

set_option maxHeartbeats 8000000 in
private theorem charac (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 211) :
    0 < kk n ∧ 0 < mm n ∧ kk n + mm n = n ∧
      3 * Nat.totient (kk n) + Nat.totient (mm n) = 6 * ee n ∧
      pr (2 ^ ee n + 3) = true := by
  interval_cases n <;> decide +kernel

end OMA.W

theorem OMA.solution : OMA.R_oeis_a234451_R1.H1 := by
  intro n h1 hn
  have h2 : 10 ≤ n := by omega
  obtain ⟨hk, hm, hs, ht, hp⟩ := OMA.W.charac n h2 hn
  exact ⟨OMA.W.kk n, OMA.W.mm n, OMA.W.ee n, hk, hm, hs, ht, OMA.W.pr_sound hp⟩
