import OMAStatements.S_mo_499779
import Mathlib

/-!
The equality is a numeral computation. A prime dividing a power of 5 or of 2 divides 5 or 2,
hence equals it because both are prime.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499779.main :=
  ⟨by norm_num, fun _ hp h => h.elim
    (fun h5 => Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h5)))
    (fun h2 => Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)))⟩
