import OMAReductions.R_oeis_a245203_R1
import Mathlib.Tactic

-- Step oeis-a245203.R1.H1: hypothesis H1 of reduction oeis-a245203.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (k) packed 7 bits per n into one natural number, each checked by `decide`.

namespace PolyH1_oeis_a245203

/-- The target property. -/
def P (n : ℕ) : Prop := ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

/-- `noDiv p f d = true` means no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (fuel `f`). -/
def noDiv (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt p (d * d) || (!(Nat.beq (p % d) 0) && noDiv p f (d + 1))

theorem noDiv_sound (p : Nat) : ∀ f d, noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with h | h
      · subst h
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h1
      · exact ih (d + 1) h2 m h hmm hdvd

/-- Trial-division primality test. -/
def isPrimeB (p : Nat) : Bool := Nat.ble 2 p && noDiv p p 2

theorem isPrimeB_sound (p : Nat) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hne : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hne
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound p p 2 hnd p.minFac hmp.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd p)


/-- The check for one `n`, with the witnesses unpacked from `f`. -/
def ok (n f : ℕ) : Bool := decide ((f / 1 % 128) ≤ n) && isPrimeB (4 * (n - (f / 1 % 128)) + 3) && isPrimeB (4 * (n + (f / 1 % 128)) + 3)

theorem ok_sound {n f : ℕ} (h : ok n f = true) : P n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact ⟨(f / 1 % 128), h0, isPrimeB_sound _ h1, isPrimeB_sound _ h2⟩

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, w => ok n (w % 128) && go k (n + 1) (w / 128)

theorem go_sound : ∀ k n w, go k n w = true → ∀ m, n ≤ m → m < n + k → P m
  | 0, _, _, _, m, h1, h2 => by omega
  | k + 1, n, w, h, m, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    by_cases hmn : m = n
    · subst hmn; exact ok_sound h.1
    · exact go_sound k (n + 1) (w / 128) h.2 m (by omega) (by omega)

def W : ℕ := 1667937974740195735496753460867156802282149629147776019332473778559980625003471277727103733756209568037682937841834064810383464304360108586248662672377264887620828854331644534352024444344535339498163919402320580568300321266328478258803351995271027176022458957575616335654817812073348396882122048943550959526202364301794629527906980612303253649528714365783429770072620838861700395920114682144181304637166401814062450061858183207081692219312258349713126737064957159755012692008961653029382385586538056694225399280573851391229085819180062789711754821417591174897894207586147170778138557429810970582959473950012401283191857550382636804020798770997593714521638165184182023715183613393996235769452732147692550269950720313047338228730114571432156145511431986226720062225634122635177429329568338653964014606495668816673277335425736111876395942829441769891267292487051499793196753643914587110742021590684000407735640280214142837250700937672433525361483105232564437079935987150318118737642197443578854741895032446774931329476793523989196629553072275192994248813899089577764577613083400663585015191217045144837054640413759394254309879916561127759999452758453832761315677043582374833135167844387828903831546387180124647224327030726932440710322790536049868446261876635310568760041744146752394787027216773584247197975948907759961071137254689211065830796087345125118788644506131248288563434718317884012375193120732596323394807342997611754510901329670230601589387975621488650586892222490675401166209739423291288868796764893674102389037680218119609530063222688890617085409350210090778698096764465985018193607001345539247312619746951156807176648943044603264195777407354422337251533906242191452822613244363740387441331142792464739005345366618208751223109297221530494827871693250117859927532531422709598616396131253465526458623191175088674206240761761276754463186581960153623085481829494828362882660857962992533917453684797564058133252135109995045955378377360690642954725219262235428563257950244386499837899939798167776863560042611839152915721702155949566028530184751271417567923035249435210894429954938083552563863330437988352

theorem cert : go 1001 0 W = true := by decide +kernel

theorem solution' : OMA.R_oeis_a245203_R1.H1 := by
  intro n h2
  exact go_sound 1001 0 W cert n (by omega) (by omega)

end PolyH1_oeis_a245203

theorem OMA.solution : OMA.R_oeis_a245203_R1.H1 := PolyH1_oeis_a245203.solution'
