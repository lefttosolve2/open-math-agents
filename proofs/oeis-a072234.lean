import OMAStatements.S_oeis_a072234
import Mathlib

/-!
# A counterexample to the Nosnag conjecture
Credit: @DanielZagaynov (Codex).

Mark Ganson conjectured that every positive integer whose decimal reversal equals
the sum of its proper divisors is divisible by three (OEIS A072234, Joseph L. Pe).
Here the witness is 1204 times the 115-digit prime certified below. The cofactor
has divisor sum 2464, so the witness has proper-divisor sum 1260*p + 2464.
Direct calculation gives precisely its reversal and gives remainder 1 modulo 3.
-/

open OMA.S_oeis_a072234

private theorem nosnag_proper_sum {p : ℕ} (hp : Nat.Prime p) (hlarge : 1204 < p) :
    (∑ d ∈ (1204 * p).properDivisors, d) = 1260 * p + 2464 := by
  have hcop : Nat.Coprime 1204 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hlarge)).symm
  have hcofactor : (∑ d ∈ (1204 : ℕ).divisors, d) = 2464 := by decide +kernel
  have heq := hcop.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hcofactor, hp.sum_divisors] at heq
  omega

private theorem nosnag_falsifies {p : ℕ} (hp : Nat.Prime p) (hlarge : 1204 < p)
    (hreverse : reverseDecimal (1204 * p) = 1260 * p + 2464)
    (hmod : ¬3 ∣ 1204 * p) : ¬ (∀ n : ℕ, IsTerm n → 3 ∣ n) := by
  intro conjecture
  exact hmod (conjecture _ ⟨by positivity, hreverse.trans (nosnag_proper_sum hp hlarge).symm⟩)


namespace NosnagLucas

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p23 : Nat.Prime 65407 := by
  refine lucas_primality 65407 (3 : ZMod 65407) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 65407 - 1 = [2^1, 3^1, 11^1, 991^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p4 : Nat.Prime 133519 := by
  refine lucas_primality 133519 (7 : ZMod 133519) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 133519 - 1 = [2^1, 3^1, 7^1, 11^1, 17^2].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p14 : Nat.Prime 388051 := by
  refine lucas_primality 388051 (14 : ZMod 388051) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 388051 - 1 = [2^1, 3^1, 5^2, 13^1, 199^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p21 : Nat.Prime 6208817 := by
  refine lucas_primality 6208817 (3 : ZMod 6208817) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 6208817 - 1 = [2^4, 388051^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p14 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p19 : Nat.Prime 495757 := by
  refine lucas_primality 495757 (2 : ZMod 495757) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 495757 - 1 = [2^2, 3^2, 47^1, 293^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p6 : Nat.Prime 16855739 := by
  refine lucas_primality 16855739 (6 : ZMod 16855739) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 16855739 - 1 = [2^1, 17^1, 495757^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p19 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p11 : Nat.Prime 2764341197 := by
  refine lucas_primality 2764341197 (2 : ZMod 2764341197) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2764341197 - 1 = [2^2, 41^1, 16855739^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p6 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p10 : Nat.Prime 275581 := by
  refine lucas_primality 275581 (2 : ZMod 275581) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 275581 - 1 = [2^2, 3^2, 5^1, 1531^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p2 : Nat.Prime 12413641 := by
  refine lucas_primality 12413641 (13 : ZMod 12413641) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 12413641 - 1 = [2^3, 3^1, 5^1, 31^1, 47^1, 71^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p15 : Nat.Prime 40960459 := by
  refine lucas_primality 40960459 (2 : ZMod 40960459) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 40960459 - 1 = [2^1, 3^3, 7^1, 11^1, 9851^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p12 : Nat.Prime 32541979726158017 := by
  refine lucas_primality 32541979726158017 (3 : ZMod 32541979726158017) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 32541979726158017 - 1 = [2^6, 12413641^1, 40960459^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p2 | exact p15 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p1 : Nat.Prime 103323844576645962828599 := by
  refine lucas_primality 103323844576645962828599 (31 : ZMod 103323844576645962828599) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 103323844576645962828599 - 1 = [2^1, 13^1, 29^1, 4211^1, 32541979726158017^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p12 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p9 : Nat.Prime 2264942888666135524567937009215337 := by
  refine lucas_primality 2264942888666135524567937009215337 (3 : ZMod 2264942888666135524567937009215337) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2264942888666135524567937009215337 - 1 = [2^3, 61^1, 163^1, 275581^1, 103323844576645962828599^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p10 | exact p1 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p18 : Nat.Prime 452873 := by
  refine lucas_primality 452873 (3 : ZMod 452873) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 452873 - 1 = [2^3, 7^1, 8087^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p20 : Nat.Prime 525332681 := by
  refine lucas_primality 525332681 (3 : ZMod 525332681) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 525332681 - 1 = [2^3, 5^1, 29^1, 452873^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p18 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p22 : Nat.Prime 62323 := by
  refine lucas_primality 62323 (2 : ZMod 62323) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 62323 - 1 = [2^1, 3^1, 13^1, 17^1, 47^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p3 : Nat.Prime 12713893 := by
  refine lucas_primality 12713893 (5 : ZMod 12713893) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 12713893 - 1 = [2^2, 3^1, 17^1, 62323^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p22 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p7 : Nat.Prime 176081 := by
  refine lucas_primality 176081 (3 : ZMod 176081) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 176081 - 1 = [2^4, 5^1, 31^1, 71^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p16 : Nat.Prime 42856354591 := by
  refine lucas_primality 42856354591 (7 : ZMod 42856354591) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 42856354591 - 1 = [2^1, 3^1, 5^1, 7^1, 19^1, 61^1, 176081^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p7 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p5 : Nat.Prime 1574677498189694685071 := by
  refine lucas_primality 1574677498189694685071 (19 : ZMod 1574677498189694685071) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 1574677498189694685071 - 1 = [2^1, 5^1, 17^2, 12713893^1, 42856354591^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p3 | exact p16 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p17 : Nat.Prime 43958429104055735715866085871746186937 := by
  refine lucas_primality 43958429104055735715866085871746186937 (5 : ZMod 43958429104055735715866085871746186937) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 43958429104055735715866085871746186937 - 1 = [2^3, 3^1, 269^1, 8231^1, 525332681^1, 1574677498189694685071^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p20 | exact p5 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p8 : Nat.Prime 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313 := by
  refine lucas_primality 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313 (3 : ZMod 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313 - 1 = [2^3, 13^1, 463^1, 2551^1, 6208817^1, 2764341197^1, 2264942888666135524567937009215337^1, 43958429104055735715866085871746186937^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p21 | exact p11 | exact p9 | exact p17 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem p13 : Nat.Prime 3514902896926153952746182549753978325406901109560332968098890439667031901109603073888788174502417475825246022066261 := by
  refine lucas_primality 3514902896926153952746182549753978325406901109560332968098890439667031901109603073888788174502417475825246022066261 (2 : ZMod 3514902896926153952746182549753978325406901109560332968098890439667031901109603073888788174502417475825246022066261) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 3514902896926153952746182549753978325406901109560332968098890439667031901109603073888788174502417475825246022066261 - 1 = [2^2, 3^3, 5^1, 11^1, 43^1, 7507^1, 65407^1, 133519^1, 209905933078495143764825001828265340800335328144658682873747879166367035391379197961915526930313^1].prod from by norm_num] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact p23 | exact p4 | exact p8 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)]; reduce_mod_char; decide)

end NosnagLucas

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072234.main) := by
  apply nosnag_falsifies NosnagLucas.p13 <;> decide +kernel
