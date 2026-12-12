import OMAStatements.S_oeis_a117769

/-! Five suffix digits and a full Lucas period give 375 cases. Residue masks exclude 373; the final two are excluded by separating the two halves of each digit factorization. -/

namespace A117769Fib

def allowed (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

instance (p : ℕ) : Decidable (allowed p) := by unfold allowed; infer_instance

def smooth (a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → allowed p

private theorem divides_fib120 {p : ℕ} (h : allowed p) : p ∣ Nat.fib 120 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact (by decide : 2 ∣ Nat.fib 3).trans (Nat.fib_dvd 3 120 (by decide))
  · exact (by decide : 3 ∣ Nat.fib 4).trans (Nat.fib_dvd 4 120 (by decide))
  · exact (by decide : 5 ∣ Nat.fib 5).trans (Nat.fib_dvd 5 120 (by decide))
  · exact (by decide : 7 ∣ Nat.fib 8).trans (Nat.fib_dvd 8 120 (by decide))

private theorem index_prime {n p : ℕ} (s : smooth (Nat.fib n)) (pp : p.Prime)
    (pn : p ∣ n) : p ∣ 120 := by
  by_contra no
  have cop : p.Coprime 120 := pp.coprime_iff_not_dvd.mpr no
  have hthree : 3 ≤ p := by
    have := pp.two_le
    by_contra! h
    have eq : p = 2 := by omega
    subst p
    exact no (by decide)
  have lower := Nat.fib_mono hthree
  change 2 ≤ Nat.fib p at lower
  obtain ⟨q, qp, qf⟩ := Nat.exists_prime_and_dvd (show Nat.fib p ≠ 1 by omega)
  have small := s q qp (qf.trans (Nat.fib_dvd p n pn))
  have bad := Nat.dvd_gcd qf (divides_fib120 small)
  rw [← Nat.fib_gcd, cop.gcd_eq_one, Nat.fib_one] at bad
  exact qp.not_dvd_one bad

private theorem prime120 {p : ℕ} (hp : p.Prime) (h : p ∣ 120) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  change p ∣ (2^3*3)*5 at h
  rcases hp.dvd_mul.mp h with h23 | h5
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · left
      exact (Nat.dvd_prime_two_le (by decide : Nat.Prime 2) hp.two_le).mp (hp.dvd_of_dvd_pow h2)
    · exact .inr (.inl ((Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hp.two_le).mp h3))
  · exact .inr (.inr ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp h5))

private theorem excludes {n d q : ℕ} (s : smooth (Nat.fib n)) (pq : q.Prime)
    (qbad : ¬ allowed q) (qf : q ∣ Nat.fib d) : ¬ d ∣ n := by
  intro dn
  exact qbad (s q pq (qf.trans (Nat.fib_dvd d n dn)))

set_option maxRecDepth 10000 in
theorem index_dvd_120 {n : ℕ} (s : smooth (Nat.fib n)) : n ∣ 120 := by
  have d16 := excludes s (by decide : Nat.Prime 47)
    (by decide : ¬ allowed 47) (by decide : 47 ∣ Nat.fib 16)
  have d9 := excludes s (by decide : Nat.Prime 17)
    (by decide : ¬ allowed 17) (by decide : 17 ∣ Nat.fib 9)
  have d25 := excludes s (by decide +kernel : Nat.Prime 3001)
    (by decide : ¬ allowed 3001) (by decide : 3001 ∣ Nat.fib 25)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 120 n).mpr
  intro p k pp hpk
  cases k with
  | zero => simp
  | succ k =>
    have pn : p ∣ n := (dvd_mul_right p (p^k)).trans (by simpa [pow_succ, mul_comm] using hpk)
    rcases prime120 pp (index_prime s pp pn) with rfl | rfl | rfl
    · by_cases h : k+1 ≤ 3
      · exact (pow_dvd_pow 2 h).trans (by decide)
      · exact False.elim (d16 ((pow_dvd_pow 2 (by omega : 4 ≤ k+1)).trans hpk))
    · by_cases h : k+1 ≤ 1
      · exact (pow_dvd_pow 3 h).trans (by decide)
      · exact False.elim (d9 ((pow_dvd_pow 3 (by omega : 2 ≤ k+1)).trans hpk))
    · by_cases h : k+1 ≤ 1
      · exact (pow_dvd_pow 5 h).trans (by decide)
      · exact False.elim (d25 ((pow_dvd_pow 5 (by omega : 2 ≤ k+1)).trans hpk))

private theorem remaining : ∀ i : Fin 121, i.val ≠ 0 → i.val ∣ 120 →
    ¬ 10 ∣ i.val → ¬ 15 ∣ i.val → ¬ 24 ∣ i.val →
    i.val ∈ ([1,2,3,4,5,6,8,12] : List ℕ) := by decide +kernel

theorem positive_smooth_fib {n : ℕ} (pos : 0 < Nat.fib n) (s : smooth (Nat.fib n)) :
    Nat.fib n ∈ ([1,2,3,5,8,21,144] : List ℕ) := by
  have h := index_dvd_120 s
  have nle := Nat.le_of_dvd (by decide : 0 < 120) h
  have d10 := excludes s (by decide : Nat.Prime 11)
    (by decide : ¬ allowed 11) (by decide : 11 ∣ Nat.fib 10)
  have d15 := excludes s (by decide : Nat.Prime 61)
    (by decide : ¬ allowed 61) (by decide : 61 ∣ Nat.fib 15)
  have d24 := excludes s (by decide : Nat.Prime 23)
    (by decide : ¬ allowed 23) (by decide : 23 ∣ Nat.fib 24)
  have nz : n ≠ 0 := by rintro rfl; simp at pos
  have indices := remaining ⟨n, by omega⟩ nz h d10 d15 d24
  change n ∈ ([1,2,3,4,5,6,8,12] : List ℕ) at indices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at indices
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end A117769Fib

namespace LucasDigitBridge

/-- Non-one digits and their original decimal positions, least significant first. -/
def exceptions (j : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: xs =>
    if a = 1 then exceptions (j+1) xs else (a,j) :: exceptions (j+1) xs

theorem exceptions_digits (ds : List ℕ) (j : ℕ) :
    ((exceptions j ds).map Prod.fst) = ds.filter (· != 1) := by
  induction ds generalizing j with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 1 <;> simp [exceptions, h, ih]

theorem exceptions_prod (ds : List ℕ) (j : ℕ) :
    ((exceptions j ds).map Prod.fst).prod = ds.prod := by
  induction ds generalizing j with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 1 <;> simp [exceptions, h, ih]

def contribution (p : ℕ × ℕ) : ℕ := (p.1-1)*10^p.2

theorem positional_balance (ds : List ℕ) (j : ℕ) (hz : 0 ∉ ds) :
    9*10^j * Nat.ofDigits 10 ds + 10^j =
      10^(j+ds.length) + 9*((exceptions j ds).map contribution).sum := by
  induction ds generalizing j with
  | nil => simp [exceptions, Nat.ofDigits]
  | cons a ds ih =>
    have ha : a ≠ 0 := by intro h; apply hz; simp [h]
    have hrest : 0 ∉ ds := by intro h; exact hz (List.mem_cons_of_mem _ h)
    have helper := ih (j+1) hrest
    rw [pow_succ 10 j] at helper
    simp only [Nat.ofDigits_cons, List.length_cons]
    rw [show j + (ds.length+1) = (j+1) + ds.length by omega]
    by_cases h : a = 1
    · subst a
      simp only [exceptions, if_true]
      nlinarith only [helper]
    · simp only [exceptions, if_neg h, List.map_cons, List.sum_cons, contribution]
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [hu]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      nlinarith only [helper]

theorem folded_power (M K : ℕ) (h : (10 : ZMod M)^K = 1) (j : ℕ) :
    (10 : ZMod M)^j = 10^(j%K) := calc
  _ = (10:ZMod M)^(j%K + K*(j/K)) := by rw [Nat.mod_add_div]
  _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem modulus_period {M K : ℕ} (hm : M ∣ 10^K-1) : (10:ZMod M)^K = 1 := by
  have h := (ZMod.natCast_eq_zero_iff (10^K-1) M).2 hm
  have hp : 1 ≤ (10:ℕ)^K := by exact Nat.pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact sub_eq_zero.mp h

def foldedContribution (M K : ℕ) (p : ℕ × ℕ) : ZMod M :=
  ((p.1-1:ℕ):ZMod M)*10^(p.2%K)

theorem folded_sum (M K : ℕ) (hm : (10:ZMod M)^K = 1) (ps : List (ℕ × ℕ)) :
    (((ps.map contribution).sum:ℕ):ZMod M) = (ps.map (foldedContribution M K)).sum := by
  induction ps with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    congr 1
    simp only [contribution,foldedContribution,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [folded_power M K hm a.2]

/-- The residue tested by a sparse decimal-digit certificate, with its digit factorization. -/
theorem decimal_sparse {n M K : ℕ} {lo hi : List ℕ}
    (hd : Nat.digits 10 n = lo ++ hi) (hz : 0 ∉ Nat.digits 10 n) (hm : M ∣ 10^K - 1) :
    let exc := exceptions lo.length hi
    (9*(n:ZMod M) + 10^(lo.length % K) =
       9*((Nat.ofDigits 10 lo : ℕ):ZMod M) + 10^((lo.length+hi.length)%K) +
         9*(exc.map (foldedContribution M K)).sum) ∧
      (Nat.digits 10 n).prod = lo.prod * (exc.map Prod.fst).prod ∧
      ∀ p ∈ (exc.map Prod.fst), 2 ≤ p ∧ p ≤ 9 := by
  dsimp only
  have hhi : 0 ∉ hi := by intro h; apply hz; rw [hd]; exact List.mem_append_right _ h
  have hs := positional_balance hi lo.length hhi
  have hn : Nat.ofDigits 10 lo + 10^lo.length*Nat.ofDigits 10 hi = n := by
    rw [← Nat.ofDigits_append, ← hd, Nat.ofDigits_digits]
  have hbal : 9*n+10^lo.length =
      9*Nat.ofDigits 10 lo + 10^(lo.length+hi.length) +
        9*((exceptions lo.length hi).map contribution).sum := by
    rw [← hn]
    nlinarith only [hs]
  have hperiod := modulus_period hm
  constructor
  · have hcast := congrArg (fun r : ℕ => (r:ZMod M)) hbal
    push_cast at hcast
    rw [folded_power M K hperiod lo.length, folded_power M K hperiod (lo.length+hi.length)] at hcast
    rw [← folded_sum M K hperiod]
    push_cast
    exact hcast
  constructor
  · rw [hd, List.prod_append, exceptions_prod]
  · intro p hp
    rw [exceptions_digits] at hp
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hp
    have hin : p ∈ Nat.digits 10 n := by rw [hd]; exact List.mem_append_right _ hmem
    have hp0 : p ≠ 0 := by rintro rfl; exact hz hin
    have hp1 : p ≠ 1 := by simpa using hnot
    have hlt := Nat.digits_lt_base (by decide : 1 < 10) hin
    omega

/-- For a zero-free integer, reduction modulo 10^d recovers the initial
    d decimal digits with no leading zero discarded. -/
theorem suffix_digits (n d : ℕ) (hz : 0 ∉ Nat.digits 10 n) :
    Nat.digits 10 (n % 10^d) = (Nat.digits 10 n).take d := by
  rw [Nat.self_mod_pow_eq_ofDigits_take d n (by decide : 2 ≤ 10)]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro v hv
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hv)
  · intro hn he
    have ha := List.getLast_mem hn
    rw [he] at ha
    exact hz (List.mem_of_mem_take ha)

/-- A certificate may compute both the known suffix and its product from
    n modulo 10^d. -/
theorem split_at_suffix (n d : ℕ) (hz : 0 ∉ Nat.digits 10 n) :
    Nat.digits 10 n = Nat.digits 10 (n % 10^d) ++ (Nat.digits 10 n).drop d := by
  rw [suffix_digits n d hz, List.take_append_drop]

end LucasDigitBridge

namespace LucasFinite

def suffixProd (z : ℕ) : ℕ :=
  (z%10)*(z/10%10)*(z/100%10)*(z/1000%10)*(z/10000%10)

def targets : ℕ → List ℕ
  | 1 => [13600, 56800, 2252800, 2260000, 2396800, 114659200, 114673600, 485516800, 486042400, 1272332800, 1272800800, 8723807200, 8723814400, 8723879200, 8723900800, 36955043200, 36955050400, 56794786075, 56794850875, 56795009275, 56795218075, 71066995426, 71067463426, 77364607780, 77364614980, 96749272000, 96749336800, 96749524000, 100695206395, 101187255214, 108985685050, 108985692250, 108985829050, 114344147341, 140238257887, 140238725887, 155523493594, 157621119256, 157621184056, 157621371256, 200897810371, 200898335971, 202243422610, 202243681810, 256479370993, 271881065854, 271881137854, 271881382654, 294537451546, 294538099546, 294538149946, 295827233599, 295827298399, 295827485599, 303199487209, 303199494409, 303199559209, 303199580809, 323395945606, 343719770689, 343719799489, 343719864289, 343719914689, 358393894516, 358394391316, 358394578516, 358394607316, 358394650516, 358519470427, 359931411991, 359932059991, 359932110391, 398927831203, 398927896003, 398928054403, 398928263203, 409837751200, 409837780000, 409837844800, 409837895200, 410032385479, 410032414279, 410032479079, 410032529479, 440978069701, 441890594560, 441891242560, 441891292960, 449999173603, 455390576803, 458712635203, 458712707203, 458722189603, 458722261603, 458722304803, 458722362403, 458722506403, 458722614403, 458722672003, 458722700803, 458722744003, 458722765603, 458722780003, 458722801603, 458722808803, 458722816003, 458722902403, 458722981603, 458722988803, 458722996003, 458723003203, 458723010403, 458723017603, 458723039203, 458723060803, 458723068003, 458723082403]
  | 2 => [114587200, 485876800, 486157600, 1272080800, 1272728800, 1272793600, 46725765148, 46725772348, 56795146075, 56795210875, 56795398075, 71066743426, 71067391426, 71067456226, 96749423200, 96749452000, 96749516800, 96749567200, 114344327341, 140238005887, 140238653887, 140238718687, 157621270456, 157621299256, 157621364056, 157621414456, 200898170371, 200898451171, 202243602610, 202866999247, 206060046958, 271880921854, 271881173854, 271881245854, 295827384799, 295827413599, 295827478399, 295827528799, 323396377606, 323396392006, 343719763489, 358393930516, 358394182516, 358394571316, 358394643316, 358519902427, 358519916827, 368955547687, 368955554887, 380867255704, 398928191203, 398928256003, 398928443203, 409837744000, 410032378279, 435883595203, 440978249701, 455390756803, 458722045603, 458722297603, 458722340803, 458722362403, 458722369603, 458722592803, 458722664803, 458722895203, 458722909603, 458722924003, 458722960003, 458722981603, 458722988803, 458723010403, 458723039203, 458723053603, 458723075203]
  | 3 => [2432800, 2440000, 485689600, 1272692800, 56795369275, 71067355426, 101187435214, 108985865050, 108985872250, 140238617887, 200897983171, 253293148000, 271880734654, 271881101854, 271881317854, 294537991546, 323396305606, 343719511489, 343719950689, 358394045716, 358394362516, 358394434516, 358519830427, 359931951991, 398928414403, 409837492000, 409837931200, 410032126279, 410032565479, 441891134560, 458721858403, 458722225603, 458722412803, 458722441603, 458722456003, 458722772803, 458722844803, 458722852003, 458722902403, 458722974403, 458723082403]
  | 4 => [27092800, 485437600, 485941600, 486056800, 486150400, 56795297275, 56795326075, 56795390875, 56795441275, 96749416000, 157621263256, 200897731171, 200898235171, 200898350371, 200898443971, 253293328000, 271880914654, 271881382654, 295827377599, 357535646389, 358394225716, 396401582458, 398928342403, 398928371203, 398928436003, 398928486403, 458722038403, 458722506403, 458722636003, 458722888003, 458723039203, 458723082403]
  | 6 => [6400, 114767200, 1272620800, 71067283426, 96749164000, 96749603200, 140238545887, 157621011256, 157621450456, 253293508000, 271881094654, 271881281854, 271881353854, 295827125599, 295827564799, 343719943489, 358394218516, 358394405716, 358394470516, 358394542516, 409837924000, 410032558279, 458722218403, 458722405603, 458722477603, 458722628803, 458722636003, 458722816003, 458722844803, 458722880803, 458722902403, 458722952803, 458723075203]
  | 8 => [485984800, 56795290075, 200898278371, 271880662654, 271881310654, 271881375454, 319773588544, 358394657716, 398928335203, 458721786403, 458722434403, 458722499203, 458723068003]
  | 9 => [486049600, 56794858075, 96749344000, 157621191256, 200898343171, 294538171546, 295827305599, 343719871489, 358394398516, 358394614516, 359932131991, 398927903203, 409837852000, 410032486279, 441891314560, 458722772803, 458722808803, 458722816003, 458723024803, 458723082403]
  | 12 => [485977600, 486121600, 56795038075, 56795477275, 96749596000, 157621443256, 200898271171, 200898415171, 253293688000, 271881274654, 295827557599, 358394585716, 398928083203, 398928522403, 458722398403, 458722996003, 458723068003]
  | 18 => [1272800800, 56795218075, 71067463426, 96749524000, 140238725887, 157621371256, 295827485599, 358394578516, 358394650516, 398928263203, 458722988803, 458722996003, 458723060803, 458723082403]
  | 24 => [486164800, 56795470075, 200898458371, 271881202654, 319773768544, 398928515203, 458722326403]
  | 36 => [486157600, 56795398075, 200898451171, 398928443203]
  | 72 => [271881382654, 458722506403]
  | _ => []

def goals : List ℕ := [1,2,3,5,8,21,144]

def modulus : ℕ := 458723083203 * 100000

def step (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1+s.2)%modulus)

def rowOK (x : ℕ) : Bool :=
  let z := x % 100000
  let v := suffixProd z
  if v=0 ∨ 144 < v then true else
    let target := (9*x+100000-9*z)%458723083203
    goals.all fun g => g%v != 0 || (targets (g/v)).contains target

def run : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, s => s
  | n+1, s => run n (step s)

def scan : ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | 0, s, stop => s == stop
  | n+1, s, stop => rowOK s.1 && scan n (step s) stop

def Covers (n : ℕ) (s t : ℕ × ℕ) : Prop :=
  run n s = t ∧ ∀ i < n, rowOK (run i s).1 = true

theorem scan_sound (n : ℕ) (s t : ℕ × ℕ) (h : scan n s t = true) : Covers n s t := by
  induction n generalizing s with
  | zero =>
    have hst : s = t := by simpa [scan] using h
    exact ⟨hst, by omega⟩
  | succ n ih =>
    obtain ⟨hfirst,htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hend, hrows⟩ := ih (step s) htail
    refine ⟨hend, ?_⟩
    intro i hil
    cases i with
    | zero => exact hfirst
    | succ i => exact hrows i (by omega)

theorem run_add (a b : ℕ) (s : ℕ × ℕ) :
    run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add,run] using ih (step s)

theorem combine (a b : ℕ) (s t u : ℕ × ℕ) (h1 : Covers a s t) (h2 : Covers b t u) :
    Covers (a+b) s u := by
  obtain ⟨ht,hr⟩ := h1
  obtain ⟨hu,hs⟩ := h2
  refine ⟨by rw [run_add,ht,hu], ?_⟩
  intro i hi
  by_cases h : i < a
  · exact hr i h
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ i)
    rw [hj,run_add,ht]
    exact hs j (by omega)

theorem rowOK_mem {x g : ℕ} (hg : g ∈ goals) (hpos : 0 < suffixProd (x%100000))
    (hd : suffixProd (x%100000) ∣ g) (hrow : rowOK x = true) :
    (9*x+100000-9*(x%100000))%458723083203 ∈ targets (g/suffixProd (x%100000)) := by
  have hgr : g ≤ 144 ∧ 0 < g := by
    simp [goals] at hg
    omega
  have hle := Nat.le_of_dvd hgr.2 hd
  simp only [rowOK,if_neg (by omega : ¬(suffixProd (x%100000) = 0 ∨
    144 < suffixProd (x%100000)))] at hrow
  have hh := List.all_eq_true.mp hrow g hg
  simpa [Nat.mod_eq_zero_of_dvd hd] using hh

private def anchor0 : ℕ × ℕ := (34862954323428123,28257341925304999)
private def anchor1 : ℕ × ℕ := (44037415987503127,366978466586876)
private def anchor2 : ℕ × ℕ := (38532738990912498,5871655468008749)
private def anchor3 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def anchor4 : ℕ × ℕ := (28143753123,31193215195353124)
private def anchor5 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def anchor6 : ℕ × ℕ := (11435084548503123,13166114365709999)
private def anchor7 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def anchor8 : ℕ × ℕ := (43591354197612498,2763268810313749)
private def anchor9 : ℕ × ℕ := (39564390072453127,476488804206251)
private def anchor10 : ℕ × ℕ := (30089851409178123,44835500110183124)
private def anchor11 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def anchor12 : ℕ × ℕ := (30089851409178123,3603274627114999)
private def anchor13 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def anchor14 : ℕ × ℕ := (43591354197612498,13304700395118749)
private def anchor15 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def anchor16 : ℕ × ℕ := (11435084548503123,16617893510913124)
private def anchor17 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def anchor18 : ℕ × ℕ := (28143753123,33028044596819999)
private def anchor19 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def anchor20 : ℕ × ℕ := (38532738990912498,5137698530723749)
private def anchor21 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def anchor22 : ℕ × ℕ := (34862954323428123,24954535726243124)
private def anchor23 : ℕ × ℕ := (34862954323428123,733956933124999)
private def anchor24 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def anchor25 : ℕ × ℕ := (38532738990912498,24220578796128749)
private def anchor26 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def anchor27 : ℕ × ℕ := (28143753123,3669830203173124)
private def anchor28 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def anchor29 : ℕ × ℕ := (11435084548503123,31515037693829999)
private def anchor30 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def anchor31 : ℕ × ℕ := (43591354197612498,21112192138433749)
private def anchor32 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def anchor33 : ℕ × ℕ := (30089851409178123,17312115118003124)
private def anchor34 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def anchor35 : ℕ × ℕ := (30089851409178123,21952197955234999)
private def anchor36 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def anchor37 : ℕ × ℕ := (43591354197612498,31653623723238749)
private def anchor38 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def anchor39 : ℕ × ℕ := (11435084548503123,34966816839033124)
private def anchor40 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def anchor41 : ℕ × ℕ := (28143753123,5504659604639999)
private def anchor42 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def anchor43 : ℕ × ℕ := (38532738990912498,23486621858843749)
private def anchor44 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def anchor45 : ℕ × ℕ := (34862954323428123,43303459054363124)
private def anchor46 : ℕ × ℕ := (34862954323428123,19082880261244999)
private def anchor47 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def anchor48 : ℕ × ℕ := (38532738990912498,42569502124248749)
private def anchor49 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def anchor50 : ℕ × ℕ := (28143753123,22018753531293124)
private def anchor51 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def anchor52 : ℕ × ℕ := (11435084548503123,3991652701649999)
private def anchor53 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def anchor54 : ℕ × ℕ := (43591354197612498,39461115466553749)
private def anchor55 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def anchor56 : ℕ × ℕ := (30089851409178123,35661038446123124)
private def anchor57 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def anchor58 : ℕ × ℕ := (30089851409178123,40301121283354999)
private def anchor59 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def anchor60 : ℕ × ℕ := (43591354197612498,4130238731058749)
private def anchor61 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def anchor62 : ℕ × ℕ := (11435084548503123,7443431846853124)
private def anchor63 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def anchor64 : ℕ × ℕ := (28143753123,23853582932759999)
private def anchor65 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def anchor66 : ℕ × ℕ := (38532738990912498,41835545186963749)
private def anchor67 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def anchor68 : ℕ × ℕ := (34862954323428123,15780074062183124)
private def anchor69 : ℕ × ℕ := (34862954323428123,37431803589364999)
private def anchor70 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def anchor71 : ℕ × ℕ := (38532738990912498,15046117132068749)
private def anchor72 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def anchor73 : ℕ × ℕ := (28143753123,40367676859413124)
private def anchor74 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def anchor75 : ℕ × ℕ := (11435084548503123,22340576029769999)
private def anchor76 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def anchor77 : ℕ × ℕ := (43591354197612498,11937730474373749)
private def anchor78 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def anchor79 : ℕ × ℕ := (30089851409178123,8137653453943124)
private def anchor80 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def anchor81 : ℕ × ℕ := (30089851409178123,12777736291174999)
private def anchor82 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def anchor83 : ℕ × ℕ := (43591354197612498,22479162059178749)
private def anchor84 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def anchor85 : ℕ × ℕ := (11435084548503123,25792355174973124)
private def anchor86 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def anchor87 : ℕ × ℕ := (28143753123,42202506260879999)
private def anchor88 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def anchor89 : ℕ × ℕ := (38532738990912498,14312160194783749)
private def anchor90 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def anchor91 : ℕ × ℕ := (34862954323428123,34128997390303124)
private def anchor92 : ℕ × ℕ := (34862954323428123,9908418597184999)
private def anchor93 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def anchor94 : ℕ × ℕ := (38532738990912498,33395040460188749)
private def anchor95 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def anchor96 : ℕ × ℕ := (28143753123,12844291867233124)
private def anchor97 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def anchor98 : ℕ × ℕ := (11435084548503123,40689499357889999)
private def anchor99 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def anchor100 : ℕ × ℕ := (43591354197612498,30286653802493749)
private def anchor101 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def anchor102 : ℕ × ℕ := (30089851409178123,26486576782063124)
private def anchor103 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def anchor104 : ℕ × ℕ := (30089851409178123,31126659619294999)
private def anchor105 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def anchor106 : ℕ × ℕ := (43591354197612498,40828085387298749)
private def anchor107 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def anchor108 : ℕ × ℕ := (11435084548503123,44141278503093124)
private def anchor109 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def anchor110 : ℕ × ℕ := (28143753123,14679121268699999)
private def anchor111 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def anchor112 : ℕ × ℕ := (38532738990912498,32661083522903749)
private def anchor113 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def anchor114 : ℕ × ℕ := (34862954323428123,6605612398123124)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_0 : Covers 250 (2,1) anchor0 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_1 : Covers 250 anchor0 anchor1 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_2 : Covers 250 anchor1 anchor2 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_3 : Covers 250 anchor2 anchor3 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_4 : Covers 250 anchor3 anchor4 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_5 : Covers 250 anchor4 anchor5 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_6 : Covers 250 anchor5 anchor6 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_7 : Covers 250 anchor6 anchor7 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_8 : Covers 250 anchor7 anchor8 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_9 : Covers 250 anchor8 anchor9 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_10 : Covers 250 anchor9 anchor10 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_11 : Covers 250 anchor10 anchor11 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_12 : Covers 250 anchor11 anchor12 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_13 : Covers 250 anchor12 anchor13 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_14 : Covers 250 anchor13 anchor14 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_15 : Covers 250 anchor14 anchor15 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_16 : Covers 250 anchor15 anchor16 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_17 : Covers 250 anchor16 anchor17 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_18 : Covers 250 anchor17 anchor18 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_19 : Covers 250 anchor18 anchor19 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_20 : Covers 250 anchor19 anchor20 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_21 : Covers 250 anchor20 anchor21 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_22 : Covers 250 anchor21 anchor22 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_23 : Covers 250 anchor22 (2,27523384992180001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_24 : Covers 250 (2,27523384992180001) anchor23 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_25 : Covers 250 anchor23 anchor24 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_26 : Covers 250 anchor24 anchor25 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_27 : Covers 250 anchor25 anchor26 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_28 : Covers 250 anchor26 anchor27 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_29 : Covers 250 anchor27 anchor28 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_30 : Covers 250 anchor28 anchor29 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_31 : Covers 250 anchor29 anchor30 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_32 : Covers 250 anchor30 anchor31 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_33 : Covers 250 anchor31 anchor32 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_34 : Covers 250 anchor32 anchor33 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_35 : Covers 250 anchor33 anchor34 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_36 : Covers 250 anchor34 anchor35 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_37 : Covers 250 anchor35 anchor36 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_38 : Covers 250 anchor36 anchor37 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_39 : Covers 250 anchor37 anchor38 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_40 : Covers 250 anchor38 anchor39 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_41 : Covers 250 anchor39 anchor40 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_42 : Covers 250 anchor40 anchor41 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_43 : Covers 250 anchor41 anchor42 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_44 : Covers 250 anchor42 anchor43 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_45 : Covers 250 anchor43 anchor44 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_46 : Covers 250 anchor44 anchor45 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_47 : Covers 250 anchor45 (2,9174461664060001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_48 : Covers 250 (2,9174461664060001) anchor46 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_49 : Covers 250 anchor46 anchor47 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_50 : Covers 250 anchor47 anchor48 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_51 : Covers 250 anchor48 anchor49 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_52 : Covers 250 anchor49 anchor50 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_53 : Covers 250 anchor50 anchor51 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_54 : Covers 250 anchor51 anchor52 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_55 : Covers 250 anchor52 anchor53 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_56 : Covers 250 anchor53 anchor54 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_57 : Covers 250 anchor54 anchor55 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_58 : Covers 250 anchor55 anchor56 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_59 : Covers 250 anchor56 anchor57 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_60 : Covers 250 anchor57 anchor58 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_61 : Covers 250 anchor58 anchor59 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_62 : Covers 250 anchor59 anchor60 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_63 : Covers 250 anchor60 anchor61 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_64 : Covers 250 anchor61 anchor62 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_65 : Covers 250 anchor62 anchor63 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_66 : Covers 250 anchor63 anchor64 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_67 : Covers 250 anchor64 anchor65 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_68 : Covers 250 anchor65 anchor66 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_69 : Covers 250 anchor66 anchor67 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_70 : Covers 250 anchor67 anchor68 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_71 : Covers 250 anchor68 (2,36697846656240001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_72 : Covers 250 (2,36697846656240001) anchor69 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_73 : Covers 250 anchor69 anchor70 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_74 : Covers 250 anchor70 anchor71 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_75 : Covers 250 anchor71 anchor72 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_76 : Covers 250 anchor72 anchor73 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_77 : Covers 250 anchor73 anchor74 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_78 : Covers 250 anchor74 anchor75 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_79 : Covers 250 anchor75 anchor76 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_80 : Covers 250 anchor76 anchor77 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_81 : Covers 250 anchor77 anchor78 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_82 : Covers 250 anchor78 anchor79 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_83 : Covers 250 anchor79 anchor80 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_84 : Covers 250 anchor80 anchor81 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_85 : Covers 250 anchor81 anchor82 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_86 : Covers 250 anchor82 anchor83 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_87 : Covers 250 anchor83 anchor84 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_88 : Covers 250 anchor84 anchor85 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_89 : Covers 250 anchor85 anchor86 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_90 : Covers 250 anchor86 anchor87 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_91 : Covers 250 anchor87 anchor88 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_92 : Covers 250 anchor88 anchor89 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_93 : Covers 250 anchor89 anchor90 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_94 : Covers 250 anchor90 anchor91 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_95 : Covers 250 anchor91 (2,18348923328120001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_96 : Covers 250 (2,18348923328120001) anchor92 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_97 : Covers 250 anchor92 anchor93 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_98 : Covers 250 anchor93 anchor94 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_99 : Covers 250 anchor94 anchor95 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_100 : Covers 250 anchor95 anchor96 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_101 : Covers 250 anchor96 anchor97 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_102 : Covers 250 anchor97 anchor98 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_103 : Covers 250 anchor98 anchor99 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_104 : Covers 250 anchor99 anchor100 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_105 : Covers 250 anchor100 anchor101 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_106 : Covers 250 anchor101 anchor102 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_107 : Covers 250 anchor102 anchor103 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_108 : Covers 250 anchor103 anchor104 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_109 : Covers 250 anchor104 anchor105 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_110 : Covers 250 anchor105 anchor106 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_111 : Covers 250 anchor106 anchor107 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_112 : Covers 250 anchor107 anchor108 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_113 : Covers 250 anchor108 anchor109 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_114 : Covers 250 anchor109 anchor110 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_115 : Covers 250 anchor110 anchor111 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_116 : Covers 250 anchor111 anchor112 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_117 : Covers 250 anchor112 anchor113 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_118 : Covers 250 anchor113 anchor114 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_119 : Covers 250 anchor114 (2,1) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_120 : Covers 250 (2,1) anchor0 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_121 : Covers 250 anchor0 anchor1 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_122 : Covers 250 anchor1 anchor2 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_123 : Covers 250 anchor2 anchor3 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_124 : Covers 250 anchor3 anchor4 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_125 : Covers 250 anchor4 anchor5 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_126 : Covers 250 anchor5 anchor6 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_127 : Covers 250 anchor6 anchor7 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_128 : Covers 250 anchor7 anchor8 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_129 : Covers 250 anchor8 anchor9 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_130 : Covers 250 anchor9 anchor10 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_131 : Covers 250 anchor10 anchor11 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_132 : Covers 250 anchor11 anchor12 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_133 : Covers 250 anchor12 anchor13 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_134 : Covers 250 anchor13 anchor14 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_135 : Covers 250 anchor14 anchor15 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_136 : Covers 250 anchor15 anchor16 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_137 : Covers 250 anchor16 anchor17 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_138 : Covers 250 anchor17 anchor18 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_139 : Covers 250 anchor18 anchor19 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_140 : Covers 250 anchor19 anchor20 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_141 : Covers 250 anchor20 anchor21 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_142 : Covers 250 anchor21 anchor22 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_143 : Covers 250 anchor22 (2,27523384992180001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_144 : Covers 250 (2,27523384992180001) anchor23 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_145 : Covers 250 anchor23 anchor24 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_146 : Covers 250 anchor24 anchor25 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_147 : Covers 250 anchor25 anchor26 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_148 : Covers 250 anchor26 anchor27 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_149 : Covers 250 anchor27 anchor28 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_150 : Covers 250 anchor28 anchor29 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_151 : Covers 250 anchor29 anchor30 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_152 : Covers 250 anchor30 anchor31 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_153 : Covers 250 anchor31 anchor32 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_154 : Covers 250 anchor32 anchor33 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_155 : Covers 250 anchor33 anchor34 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_156 : Covers 250 anchor34 anchor35 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_157 : Covers 250 anchor35 anchor36 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_158 : Covers 250 anchor36 anchor37 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_159 : Covers 250 anchor37 anchor38 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_160 : Covers 250 anchor38 anchor39 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_161 : Covers 250 anchor39 anchor40 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_162 : Covers 250 anchor40 anchor41 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_163 : Covers 250 anchor41 anchor42 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_164 : Covers 250 anchor42 anchor43 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_165 : Covers 250 anchor43 anchor44 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_166 : Covers 250 anchor44 anchor45 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_167 : Covers 250 anchor45 (2,9174461664060001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_168 : Covers 250 (2,9174461664060001) anchor46 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_169 : Covers 250 anchor46 anchor47 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_170 : Covers 250 anchor47 anchor48 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_171 : Covers 250 anchor48 anchor49 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_172 : Covers 250 anchor49 anchor50 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_173 : Covers 250 anchor50 anchor51 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_174 : Covers 250 anchor51 anchor52 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_175 : Covers 250 anchor52 anchor53 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_176 : Covers 250 anchor53 anchor54 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_177 : Covers 250 anchor54 anchor55 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_178 : Covers 250 anchor55 anchor56 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_179 : Covers 250 anchor56 anchor57 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_180 : Covers 250 anchor57 anchor58 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_181 : Covers 250 anchor58 anchor59 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_182 : Covers 250 anchor59 anchor60 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_183 : Covers 250 anchor60 anchor61 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_184 : Covers 250 anchor61 anchor62 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_185 : Covers 250 anchor62 anchor63 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_186 : Covers 250 anchor63 anchor64 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_187 : Covers 250 anchor64 anchor65 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_188 : Covers 250 anchor65 anchor66 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_189 : Covers 250 anchor66 anchor67 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_190 : Covers 250 anchor67 anchor68 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_191 : Covers 250 anchor68 (2,36697846656240001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_192 : Covers 250 (2,36697846656240001) anchor69 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_193 : Covers 250 anchor69 anchor70 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_194 : Covers 250 anchor70 anchor71 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_195 : Covers 250 anchor71 anchor72 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_196 : Covers 250 anchor72 anchor73 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_197 : Covers 250 anchor73 anchor74 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_198 : Covers 250 anchor74 anchor75 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_199 : Covers 250 anchor75 anchor76 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_200 : Covers 250 anchor76 anchor77 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_201 : Covers 250 anchor77 anchor78 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_202 : Covers 250 anchor78 anchor79 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_203 : Covers 250 anchor79 anchor80 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_204 : Covers 250 anchor80 anchor81 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_205 : Covers 250 anchor81 anchor82 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_206 : Covers 250 anchor82 anchor83 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_207 : Covers 250 anchor83 anchor84 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_208 : Covers 250 anchor84 anchor85 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_209 : Covers 250 anchor85 anchor86 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_210 : Covers 250 anchor86 anchor87 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_211 : Covers 250 anchor87 anchor88 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_212 : Covers 250 anchor88 anchor89 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_213 : Covers 250 anchor89 anchor90 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_214 : Covers 250 anchor90 anchor91 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_215 : Covers 250 anchor91 (2,18348923328120001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_216 : Covers 250 (2,18348923328120001) anchor92 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_217 : Covers 250 anchor92 anchor93 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_218 : Covers 250 anchor93 anchor94 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_219 : Covers 250 anchor94 anchor95 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_220 : Covers 250 anchor95 anchor96 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_221 : Covers 250 anchor96 anchor97 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_222 : Covers 250 anchor97 anchor98 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_223 : Covers 250 anchor98 anchor99 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_224 : Covers 250 anchor99 anchor100 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_225 : Covers 250 anchor100 anchor101 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_226 : Covers 250 anchor101 anchor102 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_227 : Covers 250 anchor102 anchor103 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_228 : Covers 250 anchor103 anchor104 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_229 : Covers 250 anchor104 anchor105 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_230 : Covers 250 anchor105 anchor106 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_231 : Covers 250 anchor106 anchor107 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_232 : Covers 250 anchor107 anchor108 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_233 : Covers 250 anchor108 anchor109 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_234 : Covers 250 anchor109 anchor110 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_235 : Covers 250 anchor110 anchor111 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_236 : Covers 250 anchor111 anchor112 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_237 : Covers 250 anchor112 anchor113 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_238 : Covers 250 anchor113 anchor114 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_239 : Covers 250 anchor114 (2,1) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_240 : Covers 250 (2,1) anchor0 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_241 : Covers 250 anchor0 anchor1 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_242 : Covers 250 anchor1 anchor2 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_243 : Covers 250 anchor2 anchor3 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_244 : Covers 250 anchor3 anchor4 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_245 : Covers 250 anchor4 anchor5 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_246 : Covers 250 anchor5 anchor6 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_247 : Covers 250 anchor6 anchor7 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_248 : Covers 250 anchor7 anchor8 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_249 : Covers 250 anchor8 anchor9 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_250 : Covers 250 anchor9 anchor10 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_251 : Covers 250 anchor10 anchor11 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_252 : Covers 250 anchor11 anchor12 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_253 : Covers 250 anchor12 anchor13 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_254 : Covers 250 anchor13 anchor14 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_255 : Covers 250 anchor14 anchor15 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_256 : Covers 250 anchor15 anchor16 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_257 : Covers 250 anchor16 anchor17 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_258 : Covers 250 anchor17 anchor18 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_259 : Covers 250 anchor18 anchor19 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_260 : Covers 250 anchor19 anchor20 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_261 : Covers 250 anchor20 anchor21 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_262 : Covers 250 anchor21 anchor22 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_263 : Covers 250 anchor22 (2,27523384992180001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_264 : Covers 250 (2,27523384992180001) anchor23 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_265 : Covers 250 anchor23 anchor24 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_266 : Covers 250 anchor24 anchor25 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_267 : Covers 250 anchor25 anchor26 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_268 : Covers 250 anchor26 anchor27 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_269 : Covers 250 anchor27 anchor28 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_270 : Covers 250 anchor28 anchor29 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_271 : Covers 250 anchor29 anchor30 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_272 : Covers 250 anchor30 anchor31 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_273 : Covers 250 anchor31 anchor32 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_274 : Covers 250 anchor32 anchor33 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_275 : Covers 250 anchor33 anchor34 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_276 : Covers 250 anchor34 anchor35 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_277 : Covers 250 anchor35 anchor36 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_278 : Covers 250 anchor36 anchor37 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_279 : Covers 250 anchor37 anchor38 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_280 : Covers 250 anchor38 anchor39 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_281 : Covers 250 anchor39 anchor40 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_282 : Covers 250 anchor40 anchor41 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_283 : Covers 250 anchor41 anchor42 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_284 : Covers 250 anchor42 anchor43 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_285 : Covers 250 anchor43 anchor44 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_286 : Covers 250 anchor44 anchor45 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_287 : Covers 250 anchor45 (2,9174461664060001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_288 : Covers 250 (2,9174461664060001) anchor46 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_289 : Covers 250 anchor46 anchor47 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_290 : Covers 250 anchor47 anchor48 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_291 : Covers 250 anchor48 anchor49 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_292 : Covers 250 anchor49 anchor50 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_293 : Covers 250 anchor50 anchor51 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_294 : Covers 250 anchor51 anchor52 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_295 : Covers 250 anchor52 anchor53 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_296 : Covers 250 anchor53 anchor54 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_297 : Covers 250 anchor54 anchor55 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_298 : Covers 250 anchor55 anchor56 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_299 : Covers 250 anchor56 anchor57 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_300 : Covers 250 anchor57 anchor58 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_301 : Covers 250 anchor58 anchor59 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_302 : Covers 250 anchor59 anchor60 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_303 : Covers 250 anchor60 anchor61 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_304 : Covers 250 anchor61 anchor62 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_305 : Covers 250 anchor62 anchor63 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_306 : Covers 250 anchor63 anchor64 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_307 : Covers 250 anchor64 anchor65 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_308 : Covers 250 anchor65 anchor66 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_309 : Covers 250 anchor66 anchor67 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_310 : Covers 250 anchor67 anchor68 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_311 : Covers 250 anchor68 (2,36697846656240001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_312 : Covers 250 (2,36697846656240001) anchor69 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_313 : Covers 250 anchor69 anchor70 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_314 : Covers 250 anchor70 anchor71 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_315 : Covers 250 anchor71 anchor72 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_316 : Covers 250 anchor72 anchor73 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_317 : Covers 250 anchor73 anchor74 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_318 : Covers 250 anchor74 anchor75 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_319 : Covers 250 anchor75 anchor76 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_320 : Covers 250 anchor76 anchor77 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_321 : Covers 250 anchor77 anchor78 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_322 : Covers 250 anchor78 anchor79 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_323 : Covers 250 anchor79 anchor80 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_324 : Covers 250 anchor80 anchor81 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_325 : Covers 250 anchor81 anchor82 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_326 : Covers 250 anchor82 anchor83 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_327 : Covers 250 anchor83 anchor84 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_328 : Covers 250 anchor84 anchor85 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_329 : Covers 250 anchor85 anchor86 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_330 : Covers 250 anchor86 anchor87 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_331 : Covers 250 anchor87 anchor88 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_332 : Covers 250 anchor88 anchor89 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_333 : Covers 250 anchor89 anchor90 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_334 : Covers 250 anchor90 anchor91 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_335 : Covers 250 anchor91 (2,18348923328120001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_336 : Covers 250 (2,18348923328120001) anchor92 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_337 : Covers 250 anchor92 anchor93 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_338 : Covers 250 anchor93 anchor94 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_339 : Covers 250 anchor94 anchor95 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_340 : Covers 250 anchor95 anchor96 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_341 : Covers 250 anchor96 anchor97 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_342 : Covers 250 anchor97 anchor98 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_343 : Covers 250 anchor98 anchor99 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_344 : Covers 250 anchor99 anchor100 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_345 : Covers 250 anchor100 anchor101 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_346 : Covers 250 anchor101 anchor102 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_347 : Covers 250 anchor102 anchor103 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_348 : Covers 250 anchor103 anchor104 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_349 : Covers 250 anchor104 anchor105 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_350 : Covers 250 anchor105 anchor106 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_351 : Covers 250 anchor106 anchor107 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_352 : Covers 250 anchor107 anchor108 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_353 : Covers 250 anchor108 anchor109 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_354 : Covers 250 anchor109 anchor110 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_355 : Covers 250 anchor110 anchor111 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_356 : Covers 250 anchor111 anchor112 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_357 : Covers 250 anchor112 anchor113 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_358 : Covers 250 anchor113 anchor114 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_359 : Covers 250 anchor114 (2,1) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_360 : Covers 250 (2,1) anchor0 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_361 : Covers 250 anchor0 anchor1 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_362 : Covers 250 anchor1 anchor2 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_363 : Covers 250 anchor2 anchor3 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_364 : Covers 250 anchor3 anchor4 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_365 : Covers 250 anchor4 anchor5 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_366 : Covers 250 anchor5 anchor6 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_367 : Covers 250 anchor6 anchor7 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_368 : Covers 250 anchor7 anchor8 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_369 : Covers 250 anchor8 anchor9 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_370 : Covers 250 anchor9 anchor10 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_371 : Covers 250 anchor10 anchor11 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_372 : Covers 250 anchor11 anchor12 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_373 : Covers 250 anchor12 anchor13 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_374 : Covers 250 anchor13 anchor14 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_375 : Covers 250 anchor14 anchor15 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_376 : Covers 250 anchor15 anchor16 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_377 : Covers 250 anchor16 anchor17 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_378 : Covers 250 anchor17 anchor18 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_379 : Covers 250 anchor18 anchor19 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_380 : Covers 250 anchor19 anchor20 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_381 : Covers 250 anchor20 anchor21 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_382 : Covers 250 anchor21 anchor22 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_383 : Covers 250 anchor22 (2,27523384992180001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_384 : Covers 250 (2,27523384992180001) anchor23 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_385 : Covers 250 anchor23 anchor24 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_386 : Covers 250 anchor24 anchor25 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_387 : Covers 250 anchor25 anchor26 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_388 : Covers 250 anchor26 anchor27 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_389 : Covers 250 anchor27 anchor28 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_390 : Covers 250 anchor28 anchor29 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_391 : Covers 250 anchor29 anchor30 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_392 : Covers 250 anchor30 anchor31 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_393 : Covers 250 anchor31 anchor32 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_394 : Covers 250 anchor32 anchor33 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_395 : Covers 250 anchor33 anchor34 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_396 : Covers 250 anchor34 anchor35 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_397 : Covers 250 anchor35 anchor36 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_398 : Covers 250 anchor36 anchor37 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_399 : Covers 250 anchor37 anchor38 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_400 : Covers 250 anchor38 anchor39 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_401 : Covers 250 anchor39 anchor40 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_402 : Covers 250 anchor40 anchor41 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_403 : Covers 250 anchor41 anchor42 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_404 : Covers 250 anchor42 anchor43 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_405 : Covers 250 anchor43 anchor44 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_406 : Covers 250 anchor44 anchor45 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_407 : Covers 250 anchor45 (2,9174461664060001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_408 : Covers 250 (2,9174461664060001) anchor46 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_409 : Covers 250 anchor46 anchor47 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_410 : Covers 250 anchor47 anchor48 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_411 : Covers 250 anchor48 anchor49 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_412 : Covers 250 anchor49 anchor50 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_413 : Covers 250 anchor50 anchor51 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_414 : Covers 250 anchor51 anchor52 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_415 : Covers 250 anchor52 anchor53 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_416 : Covers 250 anchor53 anchor54 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_417 : Covers 250 anchor54 anchor55 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_418 : Covers 250 anchor55 anchor56 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_419 : Covers 250 anchor56 anchor57 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_420 : Covers 250 anchor57 anchor58 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_421 : Covers 250 anchor58 anchor59 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_422 : Covers 250 anchor59 anchor60 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_423 : Covers 250 anchor60 anchor61 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_424 : Covers 250 anchor61 anchor62 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_425 : Covers 250 anchor62 anchor63 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_426 : Covers 250 anchor63 anchor64 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_427 : Covers 250 anchor64 anchor65 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_428 : Covers 250 anchor65 anchor66 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_429 : Covers 250 anchor66 anchor67 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_430 : Covers 250 anchor67 anchor68 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_431 : Covers 250 anchor68 (2,36697846656240001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_432 : Covers 250 (2,36697846656240001) anchor69 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_433 : Covers 250 anchor69 anchor70 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_434 : Covers 250 anchor70 anchor71 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_435 : Covers 250 anchor71 anchor72 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_436 : Covers 250 anchor72 anchor73 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_437 : Covers 250 anchor73 anchor74 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_438 : Covers 250 anchor74 anchor75 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_439 : Covers 250 anchor75 anchor76 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_440 : Covers 250 anchor76 anchor77 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_441 : Covers 250 anchor77 anchor78 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_442 : Covers 250 anchor78 anchor79 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_443 : Covers 250 anchor79 anchor80 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_444 : Covers 250 anchor80 anchor81 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_445 : Covers 250 anchor81 anchor82 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_446 : Covers 250 anchor82 anchor83 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_447 : Covers 250 anchor83 anchor84 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_448 : Covers 250 anchor84 anchor85 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_449 : Covers 250 anchor85 anchor86 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_450 : Covers 250 anchor86 anchor87 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_451 : Covers 250 anchor87 anchor88 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_452 : Covers 250 anchor88 anchor89 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_453 : Covers 250 anchor89 anchor90 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_454 : Covers 250 anchor90 anchor91 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_455 : Covers 250 anchor91 (2,18348923328120001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_456 : Covers 250 (2,18348923328120001) anchor92 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_457 : Covers 250 anchor92 anchor93 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_458 : Covers 250 anchor93 anchor94 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_459 : Covers 250 anchor94 anchor95 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_460 : Covers 250 anchor95 anchor96 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_461 : Covers 250 anchor96 anchor97 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_462 : Covers 250 anchor97 anchor98 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_463 : Covers 250 anchor98 anchor99 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_464 : Covers 250 anchor99 anchor100 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_465 : Covers 250 anchor100 anchor101 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_466 : Covers 250 anchor101 anchor102 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_467 : Covers 250 anchor102 anchor103 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_468 : Covers 250 anchor103 anchor104 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_469 : Covers 250 anchor104 anchor105 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_470 : Covers 250 anchor105 anchor106 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_471 : Covers 250 anchor106 anchor107 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_472 : Covers 250 anchor107 anchor108 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_473 : Covers 250 anchor108 anchor109 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_474 : Covers 250 anchor109 anchor110 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_475 : Covers 250 anchor110 anchor111 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_476 : Covers 250 anchor111 anchor112 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_477 : Covers 250 anchor112 anchor113 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_478 : Covers 250 anchor113 anchor114 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_479 : Covers 250 anchor114 (2,1) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_480 : Covers 250 (2,1) anchor0 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_481 : Covers 250 anchor0 anchor1 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_482 : Covers 250 anchor1 anchor2 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_483 : Covers 250 anchor2 anchor3 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_484 : Covers 250 anchor3 anchor4 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_485 : Covers 250 anchor4 anchor5 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_486 : Covers 250 anchor5 anchor6 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_487 : Covers 250 anchor6 anchor7 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_488 : Covers 250 anchor7 anchor8 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_489 : Covers 250 anchor8 anchor9 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_490 : Covers 250 anchor9 anchor10 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_491 : Covers 250 anchor10 anchor11 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_492 : Covers 250 anchor11 anchor12 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_493 : Covers 250 anchor12 anchor13 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_494 : Covers 250 anchor13 anchor14 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_495 : Covers 250 anchor14 anchor15 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_496 : Covers 250 anchor15 anchor16 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_497 : Covers 250 anchor16 anchor17 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_498 : Covers 250 anchor17 anchor18 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_499 : Covers 250 anchor18 anchor19 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_500 : Covers 250 anchor19 anchor20 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_501 : Covers 250 anchor20 anchor21 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_502 : Covers 250 anchor21 anchor22 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_503 : Covers 250 anchor22 (2,27523384992180001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_504 : Covers 250 (2,27523384992180001) anchor23 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_505 : Covers 250 anchor23 anchor24 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_506 : Covers 250 anchor24 anchor25 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_507 : Covers 250 anchor25 anchor26 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_508 : Covers 250 anchor26 anchor27 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_509 : Covers 250 anchor27 anchor28 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_510 : Covers 250 anchor28 anchor29 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_511 : Covers 250 anchor29 anchor30 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_512 : Covers 250 anchor30 anchor31 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_513 : Covers 250 anchor31 anchor32 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_514 : Covers 250 anchor32 anchor33 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_515 : Covers 250 anchor33 anchor34 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_516 : Covers 250 anchor34 anchor35 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_517 : Covers 250 anchor35 anchor36 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_518 : Covers 250 anchor36 anchor37 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_519 : Covers 250 anchor37 anchor38 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_520 : Covers 250 anchor38 anchor39 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_521 : Covers 250 anchor39 anchor40 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_522 : Covers 250 anchor40 anchor41 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_523 : Covers 250 anchor41 anchor42 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_524 : Covers 250 anchor42 anchor43 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_525 : Covers 250 anchor43 anchor44 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_526 : Covers 250 anchor44 anchor45 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_527 : Covers 250 anchor45 (2,9174461664060001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_528 : Covers 250 (2,9174461664060001) anchor46 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_529 : Covers 250 anchor46 anchor47 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_530 : Covers 250 anchor47 anchor48 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_531 : Covers 250 anchor48 anchor49 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_532 : Covers 250 anchor49 anchor50 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_533 : Covers 250 anchor50 anchor51 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_534 : Covers 250 anchor51 anchor52 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_535 : Covers 250 anchor52 anchor53 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_536 : Covers 250 anchor53 anchor54 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_537 : Covers 250 anchor54 anchor55 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_538 : Covers 250 anchor55 anchor56 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_539 : Covers 250 anchor56 anchor57 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_540 : Covers 250 anchor57 anchor58 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_541 : Covers 250 anchor58 anchor59 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_542 : Covers 250 anchor59 anchor60 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_543 : Covers 250 anchor60 anchor61 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_544 : Covers 250 anchor61 anchor62 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_545 : Covers 250 anchor62 anchor63 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_546 : Covers 250 anchor63 anchor64 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_547 : Covers 250 anchor64 anchor65 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_548 : Covers 250 anchor65 anchor66 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_549 : Covers 250 anchor66 anchor67 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_550 : Covers 250 anchor67 anchor68 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_551 : Covers 250 anchor68 (2,36697846656240001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_552 : Covers 250 (2,36697846656240001) anchor69 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_553 : Covers 250 anchor69 anchor70 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_554 : Covers 250 anchor70 anchor71 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_555 : Covers 250 anchor71 anchor72 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_556 : Covers 250 anchor72 anchor73 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_557 : Covers 250 anchor73 anchor74 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_558 : Covers 250 anchor74 anchor75 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_559 : Covers 250 anchor75 anchor76 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_560 : Covers 250 anchor76 anchor77 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_561 : Covers 250 anchor77 anchor78 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_562 : Covers 250 anchor78 anchor79 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_563 : Covers 250 anchor79 anchor80 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_564 : Covers 250 anchor80 anchor81 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_565 : Covers 250 anchor81 anchor82 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_566 : Covers 250 anchor82 anchor83 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_567 : Covers 250 anchor83 anchor84 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_568 : Covers 250 anchor84 anchor85 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_569 : Covers 250 anchor85 anchor86 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_570 : Covers 250 anchor86 anchor87 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_571 : Covers 250 anchor87 anchor88 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_572 : Covers 250 anchor88 anchor89 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_573 : Covers 250 anchor89 anchor90 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_574 : Covers 250 anchor90 anchor91 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_575 : Covers 250 anchor91 (2,18348923328120001) :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_576 : Covers 250 (2,18348923328120001) anchor92 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_577 : Covers 250 anchor92 anchor93 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_578 : Covers 250 anchor93 anchor94 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_579 : Covers 250 anchor94 anchor95 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_580 : Covers 250 anchor95 anchor96 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_581 : Covers 250 anchor96 anchor97 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_582 : Covers 250 anchor97 anchor98 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_583 : Covers 250 anchor98 anchor99 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_584 : Covers 250 anchor99 anchor100 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_585 : Covers 250 anchor100 anchor101 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_586 : Covers 250 anchor101 anchor102 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_587 : Covers 250 anchor102 anchor103 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_588 : Covers 250 anchor103 anchor104 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_589 : Covers 250 anchor104 anchor105 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_590 : Covers 250 anchor105 anchor106 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_591 : Covers 250 anchor106 anchor107 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_592 : Covers 250 anchor107 anchor108 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_593 : Covers 250 anchor108 anchor109 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_594 : Covers 250 anchor109 anchor110 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_595 : Covers 250 anchor110 anchor111 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_596 : Covers 250 anchor111 anchor112 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_597 : Covers 250 anchor112 anchor113 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_598 : Covers 250 anchor113 anchor114 :=
  scan_sound 250 _ _ (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem block_599 : Covers 250 anchor114 (2,1) :=
  scan_sound 250 _ _ (by rfl)
theorem join_0_0 : Covers 500 (2,1) anchor1 :=
  combine 250 250 _ _ _ block_0 block_1
theorem join_0_1 : Covers 500 anchor1 anchor3 :=
  combine 250 250 _ _ _ block_2 block_3
theorem join_0_2 : Covers 500 anchor3 anchor5 :=
  combine 250 250 _ _ _ block_4 block_5
theorem join_0_3 : Covers 500 anchor5 anchor7 :=
  combine 250 250 _ _ _ block_6 block_7
theorem join_0_4 : Covers 500 anchor7 anchor9 :=
  combine 250 250 _ _ _ block_8 block_9
theorem join_0_5 : Covers 500 anchor9 anchor11 :=
  combine 250 250 _ _ _ block_10 block_11
theorem join_0_6 : Covers 500 anchor11 anchor13 :=
  combine 250 250 _ _ _ block_12 block_13
theorem join_0_7 : Covers 500 anchor13 anchor15 :=
  combine 250 250 _ _ _ block_14 block_15
theorem join_0_8 : Covers 500 anchor15 anchor17 :=
  combine 250 250 _ _ _ block_16 block_17
theorem join_0_9 : Covers 500 anchor17 anchor19 :=
  combine 250 250 _ _ _ block_18 block_19
theorem join_0_10 : Covers 500 anchor19 anchor21 :=
  combine 250 250 _ _ _ block_20 block_21
theorem join_0_11 : Covers 500 anchor21 (2,27523384992180001) :=
  combine 250 250 _ _ _ block_22 block_23
theorem join_0_12 : Covers 500 (2,27523384992180001) anchor24 :=
  combine 250 250 _ _ _ block_24 block_25
theorem join_0_13 : Covers 500 anchor24 anchor26 :=
  combine 250 250 _ _ _ block_26 block_27
theorem join_0_14 : Covers 500 anchor26 anchor28 :=
  combine 250 250 _ _ _ block_28 block_29
theorem join_0_15 : Covers 500 anchor28 anchor30 :=
  combine 250 250 _ _ _ block_30 block_31
theorem join_0_16 : Covers 500 anchor30 anchor32 :=
  combine 250 250 _ _ _ block_32 block_33
theorem join_0_17 : Covers 500 anchor32 anchor34 :=
  combine 250 250 _ _ _ block_34 block_35
theorem join_0_18 : Covers 500 anchor34 anchor36 :=
  combine 250 250 _ _ _ block_36 block_37
theorem join_0_19 : Covers 500 anchor36 anchor38 :=
  combine 250 250 _ _ _ block_38 block_39
theorem join_0_20 : Covers 500 anchor38 anchor40 :=
  combine 250 250 _ _ _ block_40 block_41
theorem join_0_21 : Covers 500 anchor40 anchor42 :=
  combine 250 250 _ _ _ block_42 block_43
theorem join_0_22 : Covers 500 anchor42 anchor44 :=
  combine 250 250 _ _ _ block_44 block_45
theorem join_0_23 : Covers 500 anchor44 (2,9174461664060001) :=
  combine 250 250 _ _ _ block_46 block_47
theorem join_0_24 : Covers 500 (2,9174461664060001) anchor47 :=
  combine 250 250 _ _ _ block_48 block_49
theorem join_0_25 : Covers 500 anchor47 anchor49 :=
  combine 250 250 _ _ _ block_50 block_51
theorem join_0_26 : Covers 500 anchor49 anchor51 :=
  combine 250 250 _ _ _ block_52 block_53
theorem join_0_27 : Covers 500 anchor51 anchor53 :=
  combine 250 250 _ _ _ block_54 block_55
theorem join_0_28 : Covers 500 anchor53 anchor55 :=
  combine 250 250 _ _ _ block_56 block_57
theorem join_0_29 : Covers 500 anchor55 anchor57 :=
  combine 250 250 _ _ _ block_58 block_59
theorem join_0_30 : Covers 500 anchor57 anchor59 :=
  combine 250 250 _ _ _ block_60 block_61
theorem join_0_31 : Covers 500 anchor59 anchor61 :=
  combine 250 250 _ _ _ block_62 block_63
theorem join_0_32 : Covers 500 anchor61 anchor63 :=
  combine 250 250 _ _ _ block_64 block_65
theorem join_0_33 : Covers 500 anchor63 anchor65 :=
  combine 250 250 _ _ _ block_66 block_67
theorem join_0_34 : Covers 500 anchor65 anchor67 :=
  combine 250 250 _ _ _ block_68 block_69
theorem join_0_35 : Covers 500 anchor67 (2,36697846656240001) :=
  combine 250 250 _ _ _ block_70 block_71
theorem join_0_36 : Covers 500 (2,36697846656240001) anchor70 :=
  combine 250 250 _ _ _ block_72 block_73
theorem join_0_37 : Covers 500 anchor70 anchor72 :=
  combine 250 250 _ _ _ block_74 block_75
theorem join_0_38 : Covers 500 anchor72 anchor74 :=
  combine 250 250 _ _ _ block_76 block_77
theorem join_0_39 : Covers 500 anchor74 anchor76 :=
  combine 250 250 _ _ _ block_78 block_79
theorem join_0_40 : Covers 500 anchor76 anchor78 :=
  combine 250 250 _ _ _ block_80 block_81
theorem join_0_41 : Covers 500 anchor78 anchor80 :=
  combine 250 250 _ _ _ block_82 block_83
theorem join_0_42 : Covers 500 anchor80 anchor82 :=
  combine 250 250 _ _ _ block_84 block_85
theorem join_0_43 : Covers 500 anchor82 anchor84 :=
  combine 250 250 _ _ _ block_86 block_87
theorem join_0_44 : Covers 500 anchor84 anchor86 :=
  combine 250 250 _ _ _ block_88 block_89
theorem join_0_45 : Covers 500 anchor86 anchor88 :=
  combine 250 250 _ _ _ block_90 block_91
theorem join_0_46 : Covers 500 anchor88 anchor90 :=
  combine 250 250 _ _ _ block_92 block_93
theorem join_0_47 : Covers 500 anchor90 (2,18348923328120001) :=
  combine 250 250 _ _ _ block_94 block_95
theorem join_0_48 : Covers 500 (2,18348923328120001) anchor93 :=
  combine 250 250 _ _ _ block_96 block_97
theorem join_0_49 : Covers 500 anchor93 anchor95 :=
  combine 250 250 _ _ _ block_98 block_99
theorem join_0_50 : Covers 500 anchor95 anchor97 :=
  combine 250 250 _ _ _ block_100 block_101
theorem join_0_51 : Covers 500 anchor97 anchor99 :=
  combine 250 250 _ _ _ block_102 block_103
theorem join_0_52 : Covers 500 anchor99 anchor101 :=
  combine 250 250 _ _ _ block_104 block_105
theorem join_0_53 : Covers 500 anchor101 anchor103 :=
  combine 250 250 _ _ _ block_106 block_107
theorem join_0_54 : Covers 500 anchor103 anchor105 :=
  combine 250 250 _ _ _ block_108 block_109
theorem join_0_55 : Covers 500 anchor105 anchor107 :=
  combine 250 250 _ _ _ block_110 block_111
theorem join_0_56 : Covers 500 anchor107 anchor109 :=
  combine 250 250 _ _ _ block_112 block_113
theorem join_0_57 : Covers 500 anchor109 anchor111 :=
  combine 250 250 _ _ _ block_114 block_115
theorem join_0_58 : Covers 500 anchor111 anchor113 :=
  combine 250 250 _ _ _ block_116 block_117
theorem join_0_59 : Covers 500 anchor113 (2,1) :=
  combine 250 250 _ _ _ block_118 block_119
theorem join_0_60 : Covers 500 (2,1) anchor1 :=
  combine 250 250 _ _ _ block_120 block_121
theorem join_0_61 : Covers 500 anchor1 anchor3 :=
  combine 250 250 _ _ _ block_122 block_123
theorem join_0_62 : Covers 500 anchor3 anchor5 :=
  combine 250 250 _ _ _ block_124 block_125
theorem join_0_63 : Covers 500 anchor5 anchor7 :=
  combine 250 250 _ _ _ block_126 block_127
theorem join_0_64 : Covers 500 anchor7 anchor9 :=
  combine 250 250 _ _ _ block_128 block_129
theorem join_0_65 : Covers 500 anchor9 anchor11 :=
  combine 250 250 _ _ _ block_130 block_131
theorem join_0_66 : Covers 500 anchor11 anchor13 :=
  combine 250 250 _ _ _ block_132 block_133
theorem join_0_67 : Covers 500 anchor13 anchor15 :=
  combine 250 250 _ _ _ block_134 block_135
theorem join_0_68 : Covers 500 anchor15 anchor17 :=
  combine 250 250 _ _ _ block_136 block_137
theorem join_0_69 : Covers 500 anchor17 anchor19 :=
  combine 250 250 _ _ _ block_138 block_139
theorem join_0_70 : Covers 500 anchor19 anchor21 :=
  combine 250 250 _ _ _ block_140 block_141
theorem join_0_71 : Covers 500 anchor21 (2,27523384992180001) :=
  combine 250 250 _ _ _ block_142 block_143
theorem join_0_72 : Covers 500 (2,27523384992180001) anchor24 :=
  combine 250 250 _ _ _ block_144 block_145
theorem join_0_73 : Covers 500 anchor24 anchor26 :=
  combine 250 250 _ _ _ block_146 block_147
theorem join_0_74 : Covers 500 anchor26 anchor28 :=
  combine 250 250 _ _ _ block_148 block_149
theorem join_0_75 : Covers 500 anchor28 anchor30 :=
  combine 250 250 _ _ _ block_150 block_151
theorem join_0_76 : Covers 500 anchor30 anchor32 :=
  combine 250 250 _ _ _ block_152 block_153
theorem join_0_77 : Covers 500 anchor32 anchor34 :=
  combine 250 250 _ _ _ block_154 block_155
theorem join_0_78 : Covers 500 anchor34 anchor36 :=
  combine 250 250 _ _ _ block_156 block_157
theorem join_0_79 : Covers 500 anchor36 anchor38 :=
  combine 250 250 _ _ _ block_158 block_159
theorem join_0_80 : Covers 500 anchor38 anchor40 :=
  combine 250 250 _ _ _ block_160 block_161
theorem join_0_81 : Covers 500 anchor40 anchor42 :=
  combine 250 250 _ _ _ block_162 block_163
theorem join_0_82 : Covers 500 anchor42 anchor44 :=
  combine 250 250 _ _ _ block_164 block_165
theorem join_0_83 : Covers 500 anchor44 (2,9174461664060001) :=
  combine 250 250 _ _ _ block_166 block_167
theorem join_0_84 : Covers 500 (2,9174461664060001) anchor47 :=
  combine 250 250 _ _ _ block_168 block_169
theorem join_0_85 : Covers 500 anchor47 anchor49 :=
  combine 250 250 _ _ _ block_170 block_171
theorem join_0_86 : Covers 500 anchor49 anchor51 :=
  combine 250 250 _ _ _ block_172 block_173
theorem join_0_87 : Covers 500 anchor51 anchor53 :=
  combine 250 250 _ _ _ block_174 block_175
theorem join_0_88 : Covers 500 anchor53 anchor55 :=
  combine 250 250 _ _ _ block_176 block_177
theorem join_0_89 : Covers 500 anchor55 anchor57 :=
  combine 250 250 _ _ _ block_178 block_179
theorem join_0_90 : Covers 500 anchor57 anchor59 :=
  combine 250 250 _ _ _ block_180 block_181
theorem join_0_91 : Covers 500 anchor59 anchor61 :=
  combine 250 250 _ _ _ block_182 block_183
theorem join_0_92 : Covers 500 anchor61 anchor63 :=
  combine 250 250 _ _ _ block_184 block_185
theorem join_0_93 : Covers 500 anchor63 anchor65 :=
  combine 250 250 _ _ _ block_186 block_187
theorem join_0_94 : Covers 500 anchor65 anchor67 :=
  combine 250 250 _ _ _ block_188 block_189
theorem join_0_95 : Covers 500 anchor67 (2,36697846656240001) :=
  combine 250 250 _ _ _ block_190 block_191
theorem join_0_96 : Covers 500 (2,36697846656240001) anchor70 :=
  combine 250 250 _ _ _ block_192 block_193
theorem join_0_97 : Covers 500 anchor70 anchor72 :=
  combine 250 250 _ _ _ block_194 block_195
theorem join_0_98 : Covers 500 anchor72 anchor74 :=
  combine 250 250 _ _ _ block_196 block_197
theorem join_0_99 : Covers 500 anchor74 anchor76 :=
  combine 250 250 _ _ _ block_198 block_199
theorem join_0_100 : Covers 500 anchor76 anchor78 :=
  combine 250 250 _ _ _ block_200 block_201
theorem join_0_101 : Covers 500 anchor78 anchor80 :=
  combine 250 250 _ _ _ block_202 block_203
theorem join_0_102 : Covers 500 anchor80 anchor82 :=
  combine 250 250 _ _ _ block_204 block_205
theorem join_0_103 : Covers 500 anchor82 anchor84 :=
  combine 250 250 _ _ _ block_206 block_207
theorem join_0_104 : Covers 500 anchor84 anchor86 :=
  combine 250 250 _ _ _ block_208 block_209
theorem join_0_105 : Covers 500 anchor86 anchor88 :=
  combine 250 250 _ _ _ block_210 block_211
theorem join_0_106 : Covers 500 anchor88 anchor90 :=
  combine 250 250 _ _ _ block_212 block_213
theorem join_0_107 : Covers 500 anchor90 (2,18348923328120001) :=
  combine 250 250 _ _ _ block_214 block_215
theorem join_0_108 : Covers 500 (2,18348923328120001) anchor93 :=
  combine 250 250 _ _ _ block_216 block_217
theorem join_0_109 : Covers 500 anchor93 anchor95 :=
  combine 250 250 _ _ _ block_218 block_219
theorem join_0_110 : Covers 500 anchor95 anchor97 :=
  combine 250 250 _ _ _ block_220 block_221
theorem join_0_111 : Covers 500 anchor97 anchor99 :=
  combine 250 250 _ _ _ block_222 block_223
theorem join_0_112 : Covers 500 anchor99 anchor101 :=
  combine 250 250 _ _ _ block_224 block_225
theorem join_0_113 : Covers 500 anchor101 anchor103 :=
  combine 250 250 _ _ _ block_226 block_227
theorem join_0_114 : Covers 500 anchor103 anchor105 :=
  combine 250 250 _ _ _ block_228 block_229
theorem join_0_115 : Covers 500 anchor105 anchor107 :=
  combine 250 250 _ _ _ block_230 block_231
theorem join_0_116 : Covers 500 anchor107 anchor109 :=
  combine 250 250 _ _ _ block_232 block_233
theorem join_0_117 : Covers 500 anchor109 anchor111 :=
  combine 250 250 _ _ _ block_234 block_235
theorem join_0_118 : Covers 500 anchor111 anchor113 :=
  combine 250 250 _ _ _ block_236 block_237
theorem join_0_119 : Covers 500 anchor113 (2,1) :=
  combine 250 250 _ _ _ block_238 block_239
theorem join_0_120 : Covers 500 (2,1) anchor1 :=
  combine 250 250 _ _ _ block_240 block_241
theorem join_0_121 : Covers 500 anchor1 anchor3 :=
  combine 250 250 _ _ _ block_242 block_243
theorem join_0_122 : Covers 500 anchor3 anchor5 :=
  combine 250 250 _ _ _ block_244 block_245
theorem join_0_123 : Covers 500 anchor5 anchor7 :=
  combine 250 250 _ _ _ block_246 block_247
theorem join_0_124 : Covers 500 anchor7 anchor9 :=
  combine 250 250 _ _ _ block_248 block_249
theorem join_0_125 : Covers 500 anchor9 anchor11 :=
  combine 250 250 _ _ _ block_250 block_251
theorem join_0_126 : Covers 500 anchor11 anchor13 :=
  combine 250 250 _ _ _ block_252 block_253
theorem join_0_127 : Covers 500 anchor13 anchor15 :=
  combine 250 250 _ _ _ block_254 block_255
theorem join_0_128 : Covers 500 anchor15 anchor17 :=
  combine 250 250 _ _ _ block_256 block_257
theorem join_0_129 : Covers 500 anchor17 anchor19 :=
  combine 250 250 _ _ _ block_258 block_259
theorem join_0_130 : Covers 500 anchor19 anchor21 :=
  combine 250 250 _ _ _ block_260 block_261
theorem join_0_131 : Covers 500 anchor21 (2,27523384992180001) :=
  combine 250 250 _ _ _ block_262 block_263
theorem join_0_132 : Covers 500 (2,27523384992180001) anchor24 :=
  combine 250 250 _ _ _ block_264 block_265
theorem join_0_133 : Covers 500 anchor24 anchor26 :=
  combine 250 250 _ _ _ block_266 block_267
theorem join_0_134 : Covers 500 anchor26 anchor28 :=
  combine 250 250 _ _ _ block_268 block_269
theorem join_0_135 : Covers 500 anchor28 anchor30 :=
  combine 250 250 _ _ _ block_270 block_271
theorem join_0_136 : Covers 500 anchor30 anchor32 :=
  combine 250 250 _ _ _ block_272 block_273
theorem join_0_137 : Covers 500 anchor32 anchor34 :=
  combine 250 250 _ _ _ block_274 block_275
theorem join_0_138 : Covers 500 anchor34 anchor36 :=
  combine 250 250 _ _ _ block_276 block_277
theorem join_0_139 : Covers 500 anchor36 anchor38 :=
  combine 250 250 _ _ _ block_278 block_279
theorem join_0_140 : Covers 500 anchor38 anchor40 :=
  combine 250 250 _ _ _ block_280 block_281
theorem join_0_141 : Covers 500 anchor40 anchor42 :=
  combine 250 250 _ _ _ block_282 block_283
theorem join_0_142 : Covers 500 anchor42 anchor44 :=
  combine 250 250 _ _ _ block_284 block_285
theorem join_0_143 : Covers 500 anchor44 (2,9174461664060001) :=
  combine 250 250 _ _ _ block_286 block_287
theorem join_0_144 : Covers 500 (2,9174461664060001) anchor47 :=
  combine 250 250 _ _ _ block_288 block_289
theorem join_0_145 : Covers 500 anchor47 anchor49 :=
  combine 250 250 _ _ _ block_290 block_291
theorem join_0_146 : Covers 500 anchor49 anchor51 :=
  combine 250 250 _ _ _ block_292 block_293
theorem join_0_147 : Covers 500 anchor51 anchor53 :=
  combine 250 250 _ _ _ block_294 block_295
theorem join_0_148 : Covers 500 anchor53 anchor55 :=
  combine 250 250 _ _ _ block_296 block_297
theorem join_0_149 : Covers 500 anchor55 anchor57 :=
  combine 250 250 _ _ _ block_298 block_299
theorem join_0_150 : Covers 500 anchor57 anchor59 :=
  combine 250 250 _ _ _ block_300 block_301
theorem join_0_151 : Covers 500 anchor59 anchor61 :=
  combine 250 250 _ _ _ block_302 block_303
theorem join_0_152 : Covers 500 anchor61 anchor63 :=
  combine 250 250 _ _ _ block_304 block_305
theorem join_0_153 : Covers 500 anchor63 anchor65 :=
  combine 250 250 _ _ _ block_306 block_307
theorem join_0_154 : Covers 500 anchor65 anchor67 :=
  combine 250 250 _ _ _ block_308 block_309
theorem join_0_155 : Covers 500 anchor67 (2,36697846656240001) :=
  combine 250 250 _ _ _ block_310 block_311
theorem join_0_156 : Covers 500 (2,36697846656240001) anchor70 :=
  combine 250 250 _ _ _ block_312 block_313
theorem join_0_157 : Covers 500 anchor70 anchor72 :=
  combine 250 250 _ _ _ block_314 block_315
theorem join_0_158 : Covers 500 anchor72 anchor74 :=
  combine 250 250 _ _ _ block_316 block_317
theorem join_0_159 : Covers 500 anchor74 anchor76 :=
  combine 250 250 _ _ _ block_318 block_319
theorem join_0_160 : Covers 500 anchor76 anchor78 :=
  combine 250 250 _ _ _ block_320 block_321
theorem join_0_161 : Covers 500 anchor78 anchor80 :=
  combine 250 250 _ _ _ block_322 block_323
theorem join_0_162 : Covers 500 anchor80 anchor82 :=
  combine 250 250 _ _ _ block_324 block_325
theorem join_0_163 : Covers 500 anchor82 anchor84 :=
  combine 250 250 _ _ _ block_326 block_327
theorem join_0_164 : Covers 500 anchor84 anchor86 :=
  combine 250 250 _ _ _ block_328 block_329
theorem join_0_165 : Covers 500 anchor86 anchor88 :=
  combine 250 250 _ _ _ block_330 block_331
theorem join_0_166 : Covers 500 anchor88 anchor90 :=
  combine 250 250 _ _ _ block_332 block_333
theorem join_0_167 : Covers 500 anchor90 (2,18348923328120001) :=
  combine 250 250 _ _ _ block_334 block_335
theorem join_0_168 : Covers 500 (2,18348923328120001) anchor93 :=
  combine 250 250 _ _ _ block_336 block_337
theorem join_0_169 : Covers 500 anchor93 anchor95 :=
  combine 250 250 _ _ _ block_338 block_339
theorem join_0_170 : Covers 500 anchor95 anchor97 :=
  combine 250 250 _ _ _ block_340 block_341
theorem join_0_171 : Covers 500 anchor97 anchor99 :=
  combine 250 250 _ _ _ block_342 block_343
theorem join_0_172 : Covers 500 anchor99 anchor101 :=
  combine 250 250 _ _ _ block_344 block_345
theorem join_0_173 : Covers 500 anchor101 anchor103 :=
  combine 250 250 _ _ _ block_346 block_347
theorem join_0_174 : Covers 500 anchor103 anchor105 :=
  combine 250 250 _ _ _ block_348 block_349
theorem join_0_175 : Covers 500 anchor105 anchor107 :=
  combine 250 250 _ _ _ block_350 block_351
theorem join_0_176 : Covers 500 anchor107 anchor109 :=
  combine 250 250 _ _ _ block_352 block_353
theorem join_0_177 : Covers 500 anchor109 anchor111 :=
  combine 250 250 _ _ _ block_354 block_355
theorem join_0_178 : Covers 500 anchor111 anchor113 :=
  combine 250 250 _ _ _ block_356 block_357
theorem join_0_179 : Covers 500 anchor113 (2,1) :=
  combine 250 250 _ _ _ block_358 block_359
theorem join_0_180 : Covers 500 (2,1) anchor1 :=
  combine 250 250 _ _ _ block_360 block_361
theorem join_0_181 : Covers 500 anchor1 anchor3 :=
  combine 250 250 _ _ _ block_362 block_363
theorem join_0_182 : Covers 500 anchor3 anchor5 :=
  combine 250 250 _ _ _ block_364 block_365
theorem join_0_183 : Covers 500 anchor5 anchor7 :=
  combine 250 250 _ _ _ block_366 block_367
theorem join_0_184 : Covers 500 anchor7 anchor9 :=
  combine 250 250 _ _ _ block_368 block_369
theorem join_0_185 : Covers 500 anchor9 anchor11 :=
  combine 250 250 _ _ _ block_370 block_371
theorem join_0_186 : Covers 500 anchor11 anchor13 :=
  combine 250 250 _ _ _ block_372 block_373
theorem join_0_187 : Covers 500 anchor13 anchor15 :=
  combine 250 250 _ _ _ block_374 block_375
theorem join_0_188 : Covers 500 anchor15 anchor17 :=
  combine 250 250 _ _ _ block_376 block_377
theorem join_0_189 : Covers 500 anchor17 anchor19 :=
  combine 250 250 _ _ _ block_378 block_379
theorem join_0_190 : Covers 500 anchor19 anchor21 :=
  combine 250 250 _ _ _ block_380 block_381
theorem join_0_191 : Covers 500 anchor21 (2,27523384992180001) :=
  combine 250 250 _ _ _ block_382 block_383
theorem join_0_192 : Covers 500 (2,27523384992180001) anchor24 :=
  combine 250 250 _ _ _ block_384 block_385
theorem join_0_193 : Covers 500 anchor24 anchor26 :=
  combine 250 250 _ _ _ block_386 block_387
theorem join_0_194 : Covers 500 anchor26 anchor28 :=
  combine 250 250 _ _ _ block_388 block_389
theorem join_0_195 : Covers 500 anchor28 anchor30 :=
  combine 250 250 _ _ _ block_390 block_391
theorem join_0_196 : Covers 500 anchor30 anchor32 :=
  combine 250 250 _ _ _ block_392 block_393
theorem join_0_197 : Covers 500 anchor32 anchor34 :=
  combine 250 250 _ _ _ block_394 block_395
theorem join_0_198 : Covers 500 anchor34 anchor36 :=
  combine 250 250 _ _ _ block_396 block_397
theorem join_0_199 : Covers 500 anchor36 anchor38 :=
  combine 250 250 _ _ _ block_398 block_399
theorem join_0_200 : Covers 500 anchor38 anchor40 :=
  combine 250 250 _ _ _ block_400 block_401
theorem join_0_201 : Covers 500 anchor40 anchor42 :=
  combine 250 250 _ _ _ block_402 block_403
theorem join_0_202 : Covers 500 anchor42 anchor44 :=
  combine 250 250 _ _ _ block_404 block_405
theorem join_0_203 : Covers 500 anchor44 (2,9174461664060001) :=
  combine 250 250 _ _ _ block_406 block_407
theorem join_0_204 : Covers 500 (2,9174461664060001) anchor47 :=
  combine 250 250 _ _ _ block_408 block_409
theorem join_0_205 : Covers 500 anchor47 anchor49 :=
  combine 250 250 _ _ _ block_410 block_411
theorem join_0_206 : Covers 500 anchor49 anchor51 :=
  combine 250 250 _ _ _ block_412 block_413
theorem join_0_207 : Covers 500 anchor51 anchor53 :=
  combine 250 250 _ _ _ block_414 block_415
theorem join_0_208 : Covers 500 anchor53 anchor55 :=
  combine 250 250 _ _ _ block_416 block_417
theorem join_0_209 : Covers 500 anchor55 anchor57 :=
  combine 250 250 _ _ _ block_418 block_419
theorem join_0_210 : Covers 500 anchor57 anchor59 :=
  combine 250 250 _ _ _ block_420 block_421
theorem join_0_211 : Covers 500 anchor59 anchor61 :=
  combine 250 250 _ _ _ block_422 block_423
theorem join_0_212 : Covers 500 anchor61 anchor63 :=
  combine 250 250 _ _ _ block_424 block_425
theorem join_0_213 : Covers 500 anchor63 anchor65 :=
  combine 250 250 _ _ _ block_426 block_427
theorem join_0_214 : Covers 500 anchor65 anchor67 :=
  combine 250 250 _ _ _ block_428 block_429
theorem join_0_215 : Covers 500 anchor67 (2,36697846656240001) :=
  combine 250 250 _ _ _ block_430 block_431
theorem join_0_216 : Covers 500 (2,36697846656240001) anchor70 :=
  combine 250 250 _ _ _ block_432 block_433
theorem join_0_217 : Covers 500 anchor70 anchor72 :=
  combine 250 250 _ _ _ block_434 block_435
theorem join_0_218 : Covers 500 anchor72 anchor74 :=
  combine 250 250 _ _ _ block_436 block_437
theorem join_0_219 : Covers 500 anchor74 anchor76 :=
  combine 250 250 _ _ _ block_438 block_439
theorem join_0_220 : Covers 500 anchor76 anchor78 :=
  combine 250 250 _ _ _ block_440 block_441
theorem join_0_221 : Covers 500 anchor78 anchor80 :=
  combine 250 250 _ _ _ block_442 block_443
theorem join_0_222 : Covers 500 anchor80 anchor82 :=
  combine 250 250 _ _ _ block_444 block_445
theorem join_0_223 : Covers 500 anchor82 anchor84 :=
  combine 250 250 _ _ _ block_446 block_447
theorem join_0_224 : Covers 500 anchor84 anchor86 :=
  combine 250 250 _ _ _ block_448 block_449
theorem join_0_225 : Covers 500 anchor86 anchor88 :=
  combine 250 250 _ _ _ block_450 block_451
theorem join_0_226 : Covers 500 anchor88 anchor90 :=
  combine 250 250 _ _ _ block_452 block_453
theorem join_0_227 : Covers 500 anchor90 (2,18348923328120001) :=
  combine 250 250 _ _ _ block_454 block_455
theorem join_0_228 : Covers 500 (2,18348923328120001) anchor93 :=
  combine 250 250 _ _ _ block_456 block_457
theorem join_0_229 : Covers 500 anchor93 anchor95 :=
  combine 250 250 _ _ _ block_458 block_459
theorem join_0_230 : Covers 500 anchor95 anchor97 :=
  combine 250 250 _ _ _ block_460 block_461
theorem join_0_231 : Covers 500 anchor97 anchor99 :=
  combine 250 250 _ _ _ block_462 block_463
theorem join_0_232 : Covers 500 anchor99 anchor101 :=
  combine 250 250 _ _ _ block_464 block_465
theorem join_0_233 : Covers 500 anchor101 anchor103 :=
  combine 250 250 _ _ _ block_466 block_467
theorem join_0_234 : Covers 500 anchor103 anchor105 :=
  combine 250 250 _ _ _ block_468 block_469
theorem join_0_235 : Covers 500 anchor105 anchor107 :=
  combine 250 250 _ _ _ block_470 block_471
theorem join_0_236 : Covers 500 anchor107 anchor109 :=
  combine 250 250 _ _ _ block_472 block_473
theorem join_0_237 : Covers 500 anchor109 anchor111 :=
  combine 250 250 _ _ _ block_474 block_475
theorem join_0_238 : Covers 500 anchor111 anchor113 :=
  combine 250 250 _ _ _ block_476 block_477
theorem join_0_239 : Covers 500 anchor113 (2,1) :=
  combine 250 250 _ _ _ block_478 block_479
theorem join_0_240 : Covers 500 (2,1) anchor1 :=
  combine 250 250 _ _ _ block_480 block_481
theorem join_0_241 : Covers 500 anchor1 anchor3 :=
  combine 250 250 _ _ _ block_482 block_483
theorem join_0_242 : Covers 500 anchor3 anchor5 :=
  combine 250 250 _ _ _ block_484 block_485
theorem join_0_243 : Covers 500 anchor5 anchor7 :=
  combine 250 250 _ _ _ block_486 block_487
theorem join_0_244 : Covers 500 anchor7 anchor9 :=
  combine 250 250 _ _ _ block_488 block_489
theorem join_0_245 : Covers 500 anchor9 anchor11 :=
  combine 250 250 _ _ _ block_490 block_491
theorem join_0_246 : Covers 500 anchor11 anchor13 :=
  combine 250 250 _ _ _ block_492 block_493
theorem join_0_247 : Covers 500 anchor13 anchor15 :=
  combine 250 250 _ _ _ block_494 block_495
theorem join_0_248 : Covers 500 anchor15 anchor17 :=
  combine 250 250 _ _ _ block_496 block_497
theorem join_0_249 : Covers 500 anchor17 anchor19 :=
  combine 250 250 _ _ _ block_498 block_499
theorem join_0_250 : Covers 500 anchor19 anchor21 :=
  combine 250 250 _ _ _ block_500 block_501
theorem join_0_251 : Covers 500 anchor21 (2,27523384992180001) :=
  combine 250 250 _ _ _ block_502 block_503
theorem join_0_252 : Covers 500 (2,27523384992180001) anchor24 :=
  combine 250 250 _ _ _ block_504 block_505
theorem join_0_253 : Covers 500 anchor24 anchor26 :=
  combine 250 250 _ _ _ block_506 block_507
theorem join_0_254 : Covers 500 anchor26 anchor28 :=
  combine 250 250 _ _ _ block_508 block_509
theorem join_0_255 : Covers 500 anchor28 anchor30 :=
  combine 250 250 _ _ _ block_510 block_511
theorem join_0_256 : Covers 500 anchor30 anchor32 :=
  combine 250 250 _ _ _ block_512 block_513
theorem join_0_257 : Covers 500 anchor32 anchor34 :=
  combine 250 250 _ _ _ block_514 block_515
theorem join_0_258 : Covers 500 anchor34 anchor36 :=
  combine 250 250 _ _ _ block_516 block_517
theorem join_0_259 : Covers 500 anchor36 anchor38 :=
  combine 250 250 _ _ _ block_518 block_519
theorem join_0_260 : Covers 500 anchor38 anchor40 :=
  combine 250 250 _ _ _ block_520 block_521
theorem join_0_261 : Covers 500 anchor40 anchor42 :=
  combine 250 250 _ _ _ block_522 block_523
theorem join_0_262 : Covers 500 anchor42 anchor44 :=
  combine 250 250 _ _ _ block_524 block_525
theorem join_0_263 : Covers 500 anchor44 (2,9174461664060001) :=
  combine 250 250 _ _ _ block_526 block_527
theorem join_0_264 : Covers 500 (2,9174461664060001) anchor47 :=
  combine 250 250 _ _ _ block_528 block_529
theorem join_0_265 : Covers 500 anchor47 anchor49 :=
  combine 250 250 _ _ _ block_530 block_531
theorem join_0_266 : Covers 500 anchor49 anchor51 :=
  combine 250 250 _ _ _ block_532 block_533
theorem join_0_267 : Covers 500 anchor51 anchor53 :=
  combine 250 250 _ _ _ block_534 block_535
theorem join_0_268 : Covers 500 anchor53 anchor55 :=
  combine 250 250 _ _ _ block_536 block_537
theorem join_0_269 : Covers 500 anchor55 anchor57 :=
  combine 250 250 _ _ _ block_538 block_539
theorem join_0_270 : Covers 500 anchor57 anchor59 :=
  combine 250 250 _ _ _ block_540 block_541
theorem join_0_271 : Covers 500 anchor59 anchor61 :=
  combine 250 250 _ _ _ block_542 block_543
theorem join_0_272 : Covers 500 anchor61 anchor63 :=
  combine 250 250 _ _ _ block_544 block_545
theorem join_0_273 : Covers 500 anchor63 anchor65 :=
  combine 250 250 _ _ _ block_546 block_547
theorem join_0_274 : Covers 500 anchor65 anchor67 :=
  combine 250 250 _ _ _ block_548 block_549
theorem join_0_275 : Covers 500 anchor67 (2,36697846656240001) :=
  combine 250 250 _ _ _ block_550 block_551
theorem join_0_276 : Covers 500 (2,36697846656240001) anchor70 :=
  combine 250 250 _ _ _ block_552 block_553
theorem join_0_277 : Covers 500 anchor70 anchor72 :=
  combine 250 250 _ _ _ block_554 block_555
theorem join_0_278 : Covers 500 anchor72 anchor74 :=
  combine 250 250 _ _ _ block_556 block_557
theorem join_0_279 : Covers 500 anchor74 anchor76 :=
  combine 250 250 _ _ _ block_558 block_559
theorem join_0_280 : Covers 500 anchor76 anchor78 :=
  combine 250 250 _ _ _ block_560 block_561
theorem join_0_281 : Covers 500 anchor78 anchor80 :=
  combine 250 250 _ _ _ block_562 block_563
theorem join_0_282 : Covers 500 anchor80 anchor82 :=
  combine 250 250 _ _ _ block_564 block_565
theorem join_0_283 : Covers 500 anchor82 anchor84 :=
  combine 250 250 _ _ _ block_566 block_567
theorem join_0_284 : Covers 500 anchor84 anchor86 :=
  combine 250 250 _ _ _ block_568 block_569
theorem join_0_285 : Covers 500 anchor86 anchor88 :=
  combine 250 250 _ _ _ block_570 block_571
theorem join_0_286 : Covers 500 anchor88 anchor90 :=
  combine 250 250 _ _ _ block_572 block_573
theorem join_0_287 : Covers 500 anchor90 (2,18348923328120001) :=
  combine 250 250 _ _ _ block_574 block_575
theorem join_0_288 : Covers 500 (2,18348923328120001) anchor93 :=
  combine 250 250 _ _ _ block_576 block_577
theorem join_0_289 : Covers 500 anchor93 anchor95 :=
  combine 250 250 _ _ _ block_578 block_579
theorem join_0_290 : Covers 500 anchor95 anchor97 :=
  combine 250 250 _ _ _ block_580 block_581
theorem join_0_291 : Covers 500 anchor97 anchor99 :=
  combine 250 250 _ _ _ block_582 block_583
theorem join_0_292 : Covers 500 anchor99 anchor101 :=
  combine 250 250 _ _ _ block_584 block_585
theorem join_0_293 : Covers 500 anchor101 anchor103 :=
  combine 250 250 _ _ _ block_586 block_587
theorem join_0_294 : Covers 500 anchor103 anchor105 :=
  combine 250 250 _ _ _ block_588 block_589
theorem join_0_295 : Covers 500 anchor105 anchor107 :=
  combine 250 250 _ _ _ block_590 block_591
theorem join_0_296 : Covers 500 anchor107 anchor109 :=
  combine 250 250 _ _ _ block_592 block_593
theorem join_0_297 : Covers 500 anchor109 anchor111 :=
  combine 250 250 _ _ _ block_594 block_595
theorem join_0_298 : Covers 500 anchor111 anchor113 :=
  combine 250 250 _ _ _ block_596 block_597
theorem join_0_299 : Covers 500 anchor113 (2,1) :=
  combine 250 250 _ _ _ block_598 block_599
theorem join_1_0 : Covers 1000 (2,1) anchor3 :=
  combine 500 500 _ _ _ join_0_0 join_0_1
theorem join_1_1 : Covers 1000 anchor3 anchor7 :=
  combine 500 500 _ _ _ join_0_2 join_0_3
theorem join_1_2 : Covers 1000 anchor7 anchor11 :=
  combine 500 500 _ _ _ join_0_4 join_0_5
theorem join_1_3 : Covers 1000 anchor11 anchor15 :=
  combine 500 500 _ _ _ join_0_6 join_0_7
theorem join_1_4 : Covers 1000 anchor15 anchor19 :=
  combine 500 500 _ _ _ join_0_8 join_0_9
theorem join_1_5 : Covers 1000 anchor19 (2,27523384992180001) :=
  combine 500 500 _ _ _ join_0_10 join_0_11
theorem join_1_6 : Covers 1000 (2,27523384992180001) anchor26 :=
  combine 500 500 _ _ _ join_0_12 join_0_13
theorem join_1_7 : Covers 1000 anchor26 anchor30 :=
  combine 500 500 _ _ _ join_0_14 join_0_15
theorem join_1_8 : Covers 1000 anchor30 anchor34 :=
  combine 500 500 _ _ _ join_0_16 join_0_17
theorem join_1_9 : Covers 1000 anchor34 anchor38 :=
  combine 500 500 _ _ _ join_0_18 join_0_19
theorem join_1_10 : Covers 1000 anchor38 anchor42 :=
  combine 500 500 _ _ _ join_0_20 join_0_21
theorem join_1_11 : Covers 1000 anchor42 (2,9174461664060001) :=
  combine 500 500 _ _ _ join_0_22 join_0_23
theorem join_1_12 : Covers 1000 (2,9174461664060001) anchor49 :=
  combine 500 500 _ _ _ join_0_24 join_0_25
theorem join_1_13 : Covers 1000 anchor49 anchor53 :=
  combine 500 500 _ _ _ join_0_26 join_0_27
theorem join_1_14 : Covers 1000 anchor53 anchor57 :=
  combine 500 500 _ _ _ join_0_28 join_0_29
theorem join_1_15 : Covers 1000 anchor57 anchor61 :=
  combine 500 500 _ _ _ join_0_30 join_0_31
theorem join_1_16 : Covers 1000 anchor61 anchor65 :=
  combine 500 500 _ _ _ join_0_32 join_0_33
theorem join_1_17 : Covers 1000 anchor65 (2,36697846656240001) :=
  combine 500 500 _ _ _ join_0_34 join_0_35
theorem join_1_18 : Covers 1000 (2,36697846656240001) anchor72 :=
  combine 500 500 _ _ _ join_0_36 join_0_37
theorem join_1_19 : Covers 1000 anchor72 anchor76 :=
  combine 500 500 _ _ _ join_0_38 join_0_39
theorem join_1_20 : Covers 1000 anchor76 anchor80 :=
  combine 500 500 _ _ _ join_0_40 join_0_41
theorem join_1_21 : Covers 1000 anchor80 anchor84 :=
  combine 500 500 _ _ _ join_0_42 join_0_43
theorem join_1_22 : Covers 1000 anchor84 anchor88 :=
  combine 500 500 _ _ _ join_0_44 join_0_45
theorem join_1_23 : Covers 1000 anchor88 (2,18348923328120001) :=
  combine 500 500 _ _ _ join_0_46 join_0_47
theorem join_1_24 : Covers 1000 (2,18348923328120001) anchor95 :=
  combine 500 500 _ _ _ join_0_48 join_0_49
theorem join_1_25 : Covers 1000 anchor95 anchor99 :=
  combine 500 500 _ _ _ join_0_50 join_0_51
theorem join_1_26 : Covers 1000 anchor99 anchor103 :=
  combine 500 500 _ _ _ join_0_52 join_0_53
theorem join_1_27 : Covers 1000 anchor103 anchor107 :=
  combine 500 500 _ _ _ join_0_54 join_0_55
theorem join_1_28 : Covers 1000 anchor107 anchor111 :=
  combine 500 500 _ _ _ join_0_56 join_0_57
theorem join_1_29 : Covers 1000 anchor111 (2,1) :=
  combine 500 500 _ _ _ join_0_58 join_0_59
theorem join_1_30 : Covers 1000 (2,1) anchor3 :=
  combine 500 500 _ _ _ join_0_60 join_0_61
theorem join_1_31 : Covers 1000 anchor3 anchor7 :=
  combine 500 500 _ _ _ join_0_62 join_0_63
theorem join_1_32 : Covers 1000 anchor7 anchor11 :=
  combine 500 500 _ _ _ join_0_64 join_0_65
theorem join_1_33 : Covers 1000 anchor11 anchor15 :=
  combine 500 500 _ _ _ join_0_66 join_0_67
theorem join_1_34 : Covers 1000 anchor15 anchor19 :=
  combine 500 500 _ _ _ join_0_68 join_0_69
theorem join_1_35 : Covers 1000 anchor19 (2,27523384992180001) :=
  combine 500 500 _ _ _ join_0_70 join_0_71
theorem join_1_36 : Covers 1000 (2,27523384992180001) anchor26 :=
  combine 500 500 _ _ _ join_0_72 join_0_73
theorem join_1_37 : Covers 1000 anchor26 anchor30 :=
  combine 500 500 _ _ _ join_0_74 join_0_75
theorem join_1_38 : Covers 1000 anchor30 anchor34 :=
  combine 500 500 _ _ _ join_0_76 join_0_77
theorem join_1_39 : Covers 1000 anchor34 anchor38 :=
  combine 500 500 _ _ _ join_0_78 join_0_79
theorem join_1_40 : Covers 1000 anchor38 anchor42 :=
  combine 500 500 _ _ _ join_0_80 join_0_81
theorem join_1_41 : Covers 1000 anchor42 (2,9174461664060001) :=
  combine 500 500 _ _ _ join_0_82 join_0_83
theorem join_1_42 : Covers 1000 (2,9174461664060001) anchor49 :=
  combine 500 500 _ _ _ join_0_84 join_0_85
theorem join_1_43 : Covers 1000 anchor49 anchor53 :=
  combine 500 500 _ _ _ join_0_86 join_0_87
theorem join_1_44 : Covers 1000 anchor53 anchor57 :=
  combine 500 500 _ _ _ join_0_88 join_0_89
theorem join_1_45 : Covers 1000 anchor57 anchor61 :=
  combine 500 500 _ _ _ join_0_90 join_0_91
theorem join_1_46 : Covers 1000 anchor61 anchor65 :=
  combine 500 500 _ _ _ join_0_92 join_0_93
theorem join_1_47 : Covers 1000 anchor65 (2,36697846656240001) :=
  combine 500 500 _ _ _ join_0_94 join_0_95
theorem join_1_48 : Covers 1000 (2,36697846656240001) anchor72 :=
  combine 500 500 _ _ _ join_0_96 join_0_97
theorem join_1_49 : Covers 1000 anchor72 anchor76 :=
  combine 500 500 _ _ _ join_0_98 join_0_99
theorem join_1_50 : Covers 1000 anchor76 anchor80 :=
  combine 500 500 _ _ _ join_0_100 join_0_101
theorem join_1_51 : Covers 1000 anchor80 anchor84 :=
  combine 500 500 _ _ _ join_0_102 join_0_103
theorem join_1_52 : Covers 1000 anchor84 anchor88 :=
  combine 500 500 _ _ _ join_0_104 join_0_105
theorem join_1_53 : Covers 1000 anchor88 (2,18348923328120001) :=
  combine 500 500 _ _ _ join_0_106 join_0_107
theorem join_1_54 : Covers 1000 (2,18348923328120001) anchor95 :=
  combine 500 500 _ _ _ join_0_108 join_0_109
theorem join_1_55 : Covers 1000 anchor95 anchor99 :=
  combine 500 500 _ _ _ join_0_110 join_0_111
theorem join_1_56 : Covers 1000 anchor99 anchor103 :=
  combine 500 500 _ _ _ join_0_112 join_0_113
theorem join_1_57 : Covers 1000 anchor103 anchor107 :=
  combine 500 500 _ _ _ join_0_114 join_0_115
theorem join_1_58 : Covers 1000 anchor107 anchor111 :=
  combine 500 500 _ _ _ join_0_116 join_0_117
theorem join_1_59 : Covers 1000 anchor111 (2,1) :=
  combine 500 500 _ _ _ join_0_118 join_0_119
theorem join_1_60 : Covers 1000 (2,1) anchor3 :=
  combine 500 500 _ _ _ join_0_120 join_0_121
theorem join_1_61 : Covers 1000 anchor3 anchor7 :=
  combine 500 500 _ _ _ join_0_122 join_0_123
theorem join_1_62 : Covers 1000 anchor7 anchor11 :=
  combine 500 500 _ _ _ join_0_124 join_0_125
theorem join_1_63 : Covers 1000 anchor11 anchor15 :=
  combine 500 500 _ _ _ join_0_126 join_0_127
theorem join_1_64 : Covers 1000 anchor15 anchor19 :=
  combine 500 500 _ _ _ join_0_128 join_0_129
theorem join_1_65 : Covers 1000 anchor19 (2,27523384992180001) :=
  combine 500 500 _ _ _ join_0_130 join_0_131
theorem join_1_66 : Covers 1000 (2,27523384992180001) anchor26 :=
  combine 500 500 _ _ _ join_0_132 join_0_133
theorem join_1_67 : Covers 1000 anchor26 anchor30 :=
  combine 500 500 _ _ _ join_0_134 join_0_135
theorem join_1_68 : Covers 1000 anchor30 anchor34 :=
  combine 500 500 _ _ _ join_0_136 join_0_137
theorem join_1_69 : Covers 1000 anchor34 anchor38 :=
  combine 500 500 _ _ _ join_0_138 join_0_139
theorem join_1_70 : Covers 1000 anchor38 anchor42 :=
  combine 500 500 _ _ _ join_0_140 join_0_141
theorem join_1_71 : Covers 1000 anchor42 (2,9174461664060001) :=
  combine 500 500 _ _ _ join_0_142 join_0_143
theorem join_1_72 : Covers 1000 (2,9174461664060001) anchor49 :=
  combine 500 500 _ _ _ join_0_144 join_0_145
theorem join_1_73 : Covers 1000 anchor49 anchor53 :=
  combine 500 500 _ _ _ join_0_146 join_0_147
theorem join_1_74 : Covers 1000 anchor53 anchor57 :=
  combine 500 500 _ _ _ join_0_148 join_0_149
theorem join_1_75 : Covers 1000 anchor57 anchor61 :=
  combine 500 500 _ _ _ join_0_150 join_0_151
theorem join_1_76 : Covers 1000 anchor61 anchor65 :=
  combine 500 500 _ _ _ join_0_152 join_0_153
theorem join_1_77 : Covers 1000 anchor65 (2,36697846656240001) :=
  combine 500 500 _ _ _ join_0_154 join_0_155
theorem join_1_78 : Covers 1000 (2,36697846656240001) anchor72 :=
  combine 500 500 _ _ _ join_0_156 join_0_157
theorem join_1_79 : Covers 1000 anchor72 anchor76 :=
  combine 500 500 _ _ _ join_0_158 join_0_159
theorem join_1_80 : Covers 1000 anchor76 anchor80 :=
  combine 500 500 _ _ _ join_0_160 join_0_161
theorem join_1_81 : Covers 1000 anchor80 anchor84 :=
  combine 500 500 _ _ _ join_0_162 join_0_163
theorem join_1_82 : Covers 1000 anchor84 anchor88 :=
  combine 500 500 _ _ _ join_0_164 join_0_165
theorem join_1_83 : Covers 1000 anchor88 (2,18348923328120001) :=
  combine 500 500 _ _ _ join_0_166 join_0_167
theorem join_1_84 : Covers 1000 (2,18348923328120001) anchor95 :=
  combine 500 500 _ _ _ join_0_168 join_0_169
theorem join_1_85 : Covers 1000 anchor95 anchor99 :=
  combine 500 500 _ _ _ join_0_170 join_0_171
theorem join_1_86 : Covers 1000 anchor99 anchor103 :=
  combine 500 500 _ _ _ join_0_172 join_0_173
theorem join_1_87 : Covers 1000 anchor103 anchor107 :=
  combine 500 500 _ _ _ join_0_174 join_0_175
theorem join_1_88 : Covers 1000 anchor107 anchor111 :=
  combine 500 500 _ _ _ join_0_176 join_0_177
theorem join_1_89 : Covers 1000 anchor111 (2,1) :=
  combine 500 500 _ _ _ join_0_178 join_0_179
theorem join_1_90 : Covers 1000 (2,1) anchor3 :=
  combine 500 500 _ _ _ join_0_180 join_0_181
theorem join_1_91 : Covers 1000 anchor3 anchor7 :=
  combine 500 500 _ _ _ join_0_182 join_0_183
theorem join_1_92 : Covers 1000 anchor7 anchor11 :=
  combine 500 500 _ _ _ join_0_184 join_0_185
theorem join_1_93 : Covers 1000 anchor11 anchor15 :=
  combine 500 500 _ _ _ join_0_186 join_0_187
theorem join_1_94 : Covers 1000 anchor15 anchor19 :=
  combine 500 500 _ _ _ join_0_188 join_0_189
theorem join_1_95 : Covers 1000 anchor19 (2,27523384992180001) :=
  combine 500 500 _ _ _ join_0_190 join_0_191
theorem join_1_96 : Covers 1000 (2,27523384992180001) anchor26 :=
  combine 500 500 _ _ _ join_0_192 join_0_193
theorem join_1_97 : Covers 1000 anchor26 anchor30 :=
  combine 500 500 _ _ _ join_0_194 join_0_195
theorem join_1_98 : Covers 1000 anchor30 anchor34 :=
  combine 500 500 _ _ _ join_0_196 join_0_197
theorem join_1_99 : Covers 1000 anchor34 anchor38 :=
  combine 500 500 _ _ _ join_0_198 join_0_199
theorem join_1_100 : Covers 1000 anchor38 anchor42 :=
  combine 500 500 _ _ _ join_0_200 join_0_201
theorem join_1_101 : Covers 1000 anchor42 (2,9174461664060001) :=
  combine 500 500 _ _ _ join_0_202 join_0_203
theorem join_1_102 : Covers 1000 (2,9174461664060001) anchor49 :=
  combine 500 500 _ _ _ join_0_204 join_0_205
theorem join_1_103 : Covers 1000 anchor49 anchor53 :=
  combine 500 500 _ _ _ join_0_206 join_0_207
theorem join_1_104 : Covers 1000 anchor53 anchor57 :=
  combine 500 500 _ _ _ join_0_208 join_0_209
theorem join_1_105 : Covers 1000 anchor57 anchor61 :=
  combine 500 500 _ _ _ join_0_210 join_0_211
theorem join_1_106 : Covers 1000 anchor61 anchor65 :=
  combine 500 500 _ _ _ join_0_212 join_0_213
theorem join_1_107 : Covers 1000 anchor65 (2,36697846656240001) :=
  combine 500 500 _ _ _ join_0_214 join_0_215
theorem join_1_108 : Covers 1000 (2,36697846656240001) anchor72 :=
  combine 500 500 _ _ _ join_0_216 join_0_217
theorem join_1_109 : Covers 1000 anchor72 anchor76 :=
  combine 500 500 _ _ _ join_0_218 join_0_219
theorem join_1_110 : Covers 1000 anchor76 anchor80 :=
  combine 500 500 _ _ _ join_0_220 join_0_221
theorem join_1_111 : Covers 1000 anchor80 anchor84 :=
  combine 500 500 _ _ _ join_0_222 join_0_223
theorem join_1_112 : Covers 1000 anchor84 anchor88 :=
  combine 500 500 _ _ _ join_0_224 join_0_225
theorem join_1_113 : Covers 1000 anchor88 (2,18348923328120001) :=
  combine 500 500 _ _ _ join_0_226 join_0_227
theorem join_1_114 : Covers 1000 (2,18348923328120001) anchor95 :=
  combine 500 500 _ _ _ join_0_228 join_0_229
theorem join_1_115 : Covers 1000 anchor95 anchor99 :=
  combine 500 500 _ _ _ join_0_230 join_0_231
theorem join_1_116 : Covers 1000 anchor99 anchor103 :=
  combine 500 500 _ _ _ join_0_232 join_0_233
theorem join_1_117 : Covers 1000 anchor103 anchor107 :=
  combine 500 500 _ _ _ join_0_234 join_0_235
theorem join_1_118 : Covers 1000 anchor107 anchor111 :=
  combine 500 500 _ _ _ join_0_236 join_0_237
theorem join_1_119 : Covers 1000 anchor111 (2,1) :=
  combine 500 500 _ _ _ join_0_238 join_0_239
theorem join_1_120 : Covers 1000 (2,1) anchor3 :=
  combine 500 500 _ _ _ join_0_240 join_0_241
theorem join_1_121 : Covers 1000 anchor3 anchor7 :=
  combine 500 500 _ _ _ join_0_242 join_0_243
theorem join_1_122 : Covers 1000 anchor7 anchor11 :=
  combine 500 500 _ _ _ join_0_244 join_0_245
theorem join_1_123 : Covers 1000 anchor11 anchor15 :=
  combine 500 500 _ _ _ join_0_246 join_0_247
theorem join_1_124 : Covers 1000 anchor15 anchor19 :=
  combine 500 500 _ _ _ join_0_248 join_0_249
theorem join_1_125 : Covers 1000 anchor19 (2,27523384992180001) :=
  combine 500 500 _ _ _ join_0_250 join_0_251
theorem join_1_126 : Covers 1000 (2,27523384992180001) anchor26 :=
  combine 500 500 _ _ _ join_0_252 join_0_253
theorem join_1_127 : Covers 1000 anchor26 anchor30 :=
  combine 500 500 _ _ _ join_0_254 join_0_255
theorem join_1_128 : Covers 1000 anchor30 anchor34 :=
  combine 500 500 _ _ _ join_0_256 join_0_257
theorem join_1_129 : Covers 1000 anchor34 anchor38 :=
  combine 500 500 _ _ _ join_0_258 join_0_259
theorem join_1_130 : Covers 1000 anchor38 anchor42 :=
  combine 500 500 _ _ _ join_0_260 join_0_261
theorem join_1_131 : Covers 1000 anchor42 (2,9174461664060001) :=
  combine 500 500 _ _ _ join_0_262 join_0_263
theorem join_1_132 : Covers 1000 (2,9174461664060001) anchor49 :=
  combine 500 500 _ _ _ join_0_264 join_0_265
theorem join_1_133 : Covers 1000 anchor49 anchor53 :=
  combine 500 500 _ _ _ join_0_266 join_0_267
theorem join_1_134 : Covers 1000 anchor53 anchor57 :=
  combine 500 500 _ _ _ join_0_268 join_0_269
theorem join_1_135 : Covers 1000 anchor57 anchor61 :=
  combine 500 500 _ _ _ join_0_270 join_0_271
theorem join_1_136 : Covers 1000 anchor61 anchor65 :=
  combine 500 500 _ _ _ join_0_272 join_0_273
theorem join_1_137 : Covers 1000 anchor65 (2,36697846656240001) :=
  combine 500 500 _ _ _ join_0_274 join_0_275
theorem join_1_138 : Covers 1000 (2,36697846656240001) anchor72 :=
  combine 500 500 _ _ _ join_0_276 join_0_277
theorem join_1_139 : Covers 1000 anchor72 anchor76 :=
  combine 500 500 _ _ _ join_0_278 join_0_279
theorem join_1_140 : Covers 1000 anchor76 anchor80 :=
  combine 500 500 _ _ _ join_0_280 join_0_281
theorem join_1_141 : Covers 1000 anchor80 anchor84 :=
  combine 500 500 _ _ _ join_0_282 join_0_283
theorem join_1_142 : Covers 1000 anchor84 anchor88 :=
  combine 500 500 _ _ _ join_0_284 join_0_285
theorem join_1_143 : Covers 1000 anchor88 (2,18348923328120001) :=
  combine 500 500 _ _ _ join_0_286 join_0_287
theorem join_1_144 : Covers 1000 (2,18348923328120001) anchor95 :=
  combine 500 500 _ _ _ join_0_288 join_0_289
theorem join_1_145 : Covers 1000 anchor95 anchor99 :=
  combine 500 500 _ _ _ join_0_290 join_0_291
theorem join_1_146 : Covers 1000 anchor99 anchor103 :=
  combine 500 500 _ _ _ join_0_292 join_0_293
theorem join_1_147 : Covers 1000 anchor103 anchor107 :=
  combine 500 500 _ _ _ join_0_294 join_0_295
theorem join_1_148 : Covers 1000 anchor107 anchor111 :=
  combine 500 500 _ _ _ join_0_296 join_0_297
theorem join_1_149 : Covers 1000 anchor111 (2,1) :=
  combine 500 500 _ _ _ join_0_298 join_0_299
theorem join_2_0 : Covers 2000 (2,1) anchor7 :=
  combine 1000 1000 _ _ _ join_1_0 join_1_1
theorem join_2_1 : Covers 2000 anchor7 anchor15 :=
  combine 1000 1000 _ _ _ join_1_2 join_1_3
theorem join_2_2 : Covers 2000 anchor15 (2,27523384992180001) :=
  combine 1000 1000 _ _ _ join_1_4 join_1_5
theorem join_2_3 : Covers 2000 (2,27523384992180001) anchor30 :=
  combine 1000 1000 _ _ _ join_1_6 join_1_7
theorem join_2_4 : Covers 2000 anchor30 anchor38 :=
  combine 1000 1000 _ _ _ join_1_8 join_1_9
theorem join_2_5 : Covers 2000 anchor38 (2,9174461664060001) :=
  combine 1000 1000 _ _ _ join_1_10 join_1_11
theorem join_2_6 : Covers 2000 (2,9174461664060001) anchor53 :=
  combine 1000 1000 _ _ _ join_1_12 join_1_13
theorem join_2_7 : Covers 2000 anchor53 anchor61 :=
  combine 1000 1000 _ _ _ join_1_14 join_1_15
theorem join_2_8 : Covers 2000 anchor61 (2,36697846656240001) :=
  combine 1000 1000 _ _ _ join_1_16 join_1_17
theorem join_2_9 : Covers 2000 (2,36697846656240001) anchor76 :=
  combine 1000 1000 _ _ _ join_1_18 join_1_19
theorem join_2_10 : Covers 2000 anchor76 anchor84 :=
  combine 1000 1000 _ _ _ join_1_20 join_1_21
theorem join_2_11 : Covers 2000 anchor84 (2,18348923328120001) :=
  combine 1000 1000 _ _ _ join_1_22 join_1_23
theorem join_2_12 : Covers 2000 (2,18348923328120001) anchor99 :=
  combine 1000 1000 _ _ _ join_1_24 join_1_25
theorem join_2_13 : Covers 2000 anchor99 anchor107 :=
  combine 1000 1000 _ _ _ join_1_26 join_1_27
theorem join_2_14 : Covers 2000 anchor107 (2,1) :=
  combine 1000 1000 _ _ _ join_1_28 join_1_29
theorem join_2_15 : Covers 2000 (2,1) anchor7 :=
  combine 1000 1000 _ _ _ join_1_30 join_1_31
theorem join_2_16 : Covers 2000 anchor7 anchor15 :=
  combine 1000 1000 _ _ _ join_1_32 join_1_33
theorem join_2_17 : Covers 2000 anchor15 (2,27523384992180001) :=
  combine 1000 1000 _ _ _ join_1_34 join_1_35
theorem join_2_18 : Covers 2000 (2,27523384992180001) anchor30 :=
  combine 1000 1000 _ _ _ join_1_36 join_1_37
theorem join_2_19 : Covers 2000 anchor30 anchor38 :=
  combine 1000 1000 _ _ _ join_1_38 join_1_39
theorem join_2_20 : Covers 2000 anchor38 (2,9174461664060001) :=
  combine 1000 1000 _ _ _ join_1_40 join_1_41
theorem join_2_21 : Covers 2000 (2,9174461664060001) anchor53 :=
  combine 1000 1000 _ _ _ join_1_42 join_1_43
theorem join_2_22 : Covers 2000 anchor53 anchor61 :=
  combine 1000 1000 _ _ _ join_1_44 join_1_45
theorem join_2_23 : Covers 2000 anchor61 (2,36697846656240001) :=
  combine 1000 1000 _ _ _ join_1_46 join_1_47
theorem join_2_24 : Covers 2000 (2,36697846656240001) anchor76 :=
  combine 1000 1000 _ _ _ join_1_48 join_1_49
theorem join_2_25 : Covers 2000 anchor76 anchor84 :=
  combine 1000 1000 _ _ _ join_1_50 join_1_51
theorem join_2_26 : Covers 2000 anchor84 (2,18348923328120001) :=
  combine 1000 1000 _ _ _ join_1_52 join_1_53
theorem join_2_27 : Covers 2000 (2,18348923328120001) anchor99 :=
  combine 1000 1000 _ _ _ join_1_54 join_1_55
theorem join_2_28 : Covers 2000 anchor99 anchor107 :=
  combine 1000 1000 _ _ _ join_1_56 join_1_57
theorem join_2_29 : Covers 2000 anchor107 (2,1) :=
  combine 1000 1000 _ _ _ join_1_58 join_1_59
theorem join_2_30 : Covers 2000 (2,1) anchor7 :=
  combine 1000 1000 _ _ _ join_1_60 join_1_61
theorem join_2_31 : Covers 2000 anchor7 anchor15 :=
  combine 1000 1000 _ _ _ join_1_62 join_1_63
theorem join_2_32 : Covers 2000 anchor15 (2,27523384992180001) :=
  combine 1000 1000 _ _ _ join_1_64 join_1_65
theorem join_2_33 : Covers 2000 (2,27523384992180001) anchor30 :=
  combine 1000 1000 _ _ _ join_1_66 join_1_67
theorem join_2_34 : Covers 2000 anchor30 anchor38 :=
  combine 1000 1000 _ _ _ join_1_68 join_1_69
theorem join_2_35 : Covers 2000 anchor38 (2,9174461664060001) :=
  combine 1000 1000 _ _ _ join_1_70 join_1_71
theorem join_2_36 : Covers 2000 (2,9174461664060001) anchor53 :=
  combine 1000 1000 _ _ _ join_1_72 join_1_73
theorem join_2_37 : Covers 2000 anchor53 anchor61 :=
  combine 1000 1000 _ _ _ join_1_74 join_1_75
theorem join_2_38 : Covers 2000 anchor61 (2,36697846656240001) :=
  combine 1000 1000 _ _ _ join_1_76 join_1_77
theorem join_2_39 : Covers 2000 (2,36697846656240001) anchor76 :=
  combine 1000 1000 _ _ _ join_1_78 join_1_79
theorem join_2_40 : Covers 2000 anchor76 anchor84 :=
  combine 1000 1000 _ _ _ join_1_80 join_1_81
theorem join_2_41 : Covers 2000 anchor84 (2,18348923328120001) :=
  combine 1000 1000 _ _ _ join_1_82 join_1_83
theorem join_2_42 : Covers 2000 (2,18348923328120001) anchor99 :=
  combine 1000 1000 _ _ _ join_1_84 join_1_85
theorem join_2_43 : Covers 2000 anchor99 anchor107 :=
  combine 1000 1000 _ _ _ join_1_86 join_1_87
theorem join_2_44 : Covers 2000 anchor107 (2,1) :=
  combine 1000 1000 _ _ _ join_1_88 join_1_89
theorem join_2_45 : Covers 2000 (2,1) anchor7 :=
  combine 1000 1000 _ _ _ join_1_90 join_1_91
theorem join_2_46 : Covers 2000 anchor7 anchor15 :=
  combine 1000 1000 _ _ _ join_1_92 join_1_93
theorem join_2_47 : Covers 2000 anchor15 (2,27523384992180001) :=
  combine 1000 1000 _ _ _ join_1_94 join_1_95
theorem join_2_48 : Covers 2000 (2,27523384992180001) anchor30 :=
  combine 1000 1000 _ _ _ join_1_96 join_1_97
theorem join_2_49 : Covers 2000 anchor30 anchor38 :=
  combine 1000 1000 _ _ _ join_1_98 join_1_99
theorem join_2_50 : Covers 2000 anchor38 (2,9174461664060001) :=
  combine 1000 1000 _ _ _ join_1_100 join_1_101
theorem join_2_51 : Covers 2000 (2,9174461664060001) anchor53 :=
  combine 1000 1000 _ _ _ join_1_102 join_1_103
theorem join_2_52 : Covers 2000 anchor53 anchor61 :=
  combine 1000 1000 _ _ _ join_1_104 join_1_105
theorem join_2_53 : Covers 2000 anchor61 (2,36697846656240001) :=
  combine 1000 1000 _ _ _ join_1_106 join_1_107
theorem join_2_54 : Covers 2000 (2,36697846656240001) anchor76 :=
  combine 1000 1000 _ _ _ join_1_108 join_1_109
theorem join_2_55 : Covers 2000 anchor76 anchor84 :=
  combine 1000 1000 _ _ _ join_1_110 join_1_111
theorem join_2_56 : Covers 2000 anchor84 (2,18348923328120001) :=
  combine 1000 1000 _ _ _ join_1_112 join_1_113
theorem join_2_57 : Covers 2000 (2,18348923328120001) anchor99 :=
  combine 1000 1000 _ _ _ join_1_114 join_1_115
theorem join_2_58 : Covers 2000 anchor99 anchor107 :=
  combine 1000 1000 _ _ _ join_1_116 join_1_117
theorem join_2_59 : Covers 2000 anchor107 (2,1) :=
  combine 1000 1000 _ _ _ join_1_118 join_1_119
theorem join_2_60 : Covers 2000 (2,1) anchor7 :=
  combine 1000 1000 _ _ _ join_1_120 join_1_121
theorem join_2_61 : Covers 2000 anchor7 anchor15 :=
  combine 1000 1000 _ _ _ join_1_122 join_1_123
theorem join_2_62 : Covers 2000 anchor15 (2,27523384992180001) :=
  combine 1000 1000 _ _ _ join_1_124 join_1_125
theorem join_2_63 : Covers 2000 (2,27523384992180001) anchor30 :=
  combine 1000 1000 _ _ _ join_1_126 join_1_127
theorem join_2_64 : Covers 2000 anchor30 anchor38 :=
  combine 1000 1000 _ _ _ join_1_128 join_1_129
theorem join_2_65 : Covers 2000 anchor38 (2,9174461664060001) :=
  combine 1000 1000 _ _ _ join_1_130 join_1_131
theorem join_2_66 : Covers 2000 (2,9174461664060001) anchor53 :=
  combine 1000 1000 _ _ _ join_1_132 join_1_133
theorem join_2_67 : Covers 2000 anchor53 anchor61 :=
  combine 1000 1000 _ _ _ join_1_134 join_1_135
theorem join_2_68 : Covers 2000 anchor61 (2,36697846656240001) :=
  combine 1000 1000 _ _ _ join_1_136 join_1_137
theorem join_2_69 : Covers 2000 (2,36697846656240001) anchor76 :=
  combine 1000 1000 _ _ _ join_1_138 join_1_139
theorem join_2_70 : Covers 2000 anchor76 anchor84 :=
  combine 1000 1000 _ _ _ join_1_140 join_1_141
theorem join_2_71 : Covers 2000 anchor84 (2,18348923328120001) :=
  combine 1000 1000 _ _ _ join_1_142 join_1_143
theorem join_2_72 : Covers 2000 (2,18348923328120001) anchor99 :=
  combine 1000 1000 _ _ _ join_1_144 join_1_145
theorem join_2_73 : Covers 2000 anchor99 anchor107 :=
  combine 1000 1000 _ _ _ join_1_146 join_1_147
theorem join_2_74 : Covers 2000 anchor107 (2,1) :=
  combine 1000 1000 _ _ _ join_1_148 join_1_149
theorem join_3_0 : Covers 4000 (2,1) anchor15 :=
  combine 2000 2000 _ _ _ join_2_0 join_2_1
theorem join_3_1 : Covers 4000 anchor15 anchor30 :=
  combine 2000 2000 _ _ _ join_2_2 join_2_3
theorem join_3_2 : Covers 4000 anchor30 (2,9174461664060001) :=
  combine 2000 2000 _ _ _ join_2_4 join_2_5
theorem join_3_3 : Covers 4000 (2,9174461664060001) anchor61 :=
  combine 2000 2000 _ _ _ join_2_6 join_2_7
theorem join_3_4 : Covers 4000 anchor61 anchor76 :=
  combine 2000 2000 _ _ _ join_2_8 join_2_9
theorem join_3_5 : Covers 4000 anchor76 (2,18348923328120001) :=
  combine 2000 2000 _ _ _ join_2_10 join_2_11
theorem join_3_6 : Covers 4000 (2,18348923328120001) anchor107 :=
  combine 2000 2000 _ _ _ join_2_12 join_2_13
theorem join_3_7 : Covers 4000 anchor107 anchor7 :=
  combine 2000 2000 _ _ _ join_2_14 join_2_15
theorem join_3_8 : Covers 4000 anchor7 (2,27523384992180001) :=
  combine 2000 2000 _ _ _ join_2_16 join_2_17
theorem join_3_9 : Covers 4000 (2,27523384992180001) anchor38 :=
  combine 2000 2000 _ _ _ join_2_18 join_2_19
theorem join_3_10 : Covers 4000 anchor38 anchor53 :=
  combine 2000 2000 _ _ _ join_2_20 join_2_21
theorem join_3_11 : Covers 4000 anchor53 (2,36697846656240001) :=
  combine 2000 2000 _ _ _ join_2_22 join_2_23
theorem join_3_12 : Covers 4000 (2,36697846656240001) anchor84 :=
  combine 2000 2000 _ _ _ join_2_24 join_2_25
theorem join_3_13 : Covers 4000 anchor84 anchor99 :=
  combine 2000 2000 _ _ _ join_2_26 join_2_27
theorem join_3_14 : Covers 4000 anchor99 (2,1) :=
  combine 2000 2000 _ _ _ join_2_28 join_2_29
theorem join_3_15 : Covers 4000 (2,1) anchor15 :=
  combine 2000 2000 _ _ _ join_2_30 join_2_31
theorem join_3_16 : Covers 4000 anchor15 anchor30 :=
  combine 2000 2000 _ _ _ join_2_32 join_2_33
theorem join_3_17 : Covers 4000 anchor30 (2,9174461664060001) :=
  combine 2000 2000 _ _ _ join_2_34 join_2_35
theorem join_3_18 : Covers 4000 (2,9174461664060001) anchor61 :=
  combine 2000 2000 _ _ _ join_2_36 join_2_37
theorem join_3_19 : Covers 4000 anchor61 anchor76 :=
  combine 2000 2000 _ _ _ join_2_38 join_2_39
theorem join_3_20 : Covers 4000 anchor76 (2,18348923328120001) :=
  combine 2000 2000 _ _ _ join_2_40 join_2_41
theorem join_3_21 : Covers 4000 (2,18348923328120001) anchor107 :=
  combine 2000 2000 _ _ _ join_2_42 join_2_43
theorem join_3_22 : Covers 4000 anchor107 anchor7 :=
  combine 2000 2000 _ _ _ join_2_44 join_2_45
theorem join_3_23 : Covers 4000 anchor7 (2,27523384992180001) :=
  combine 2000 2000 _ _ _ join_2_46 join_2_47
theorem join_3_24 : Covers 4000 (2,27523384992180001) anchor38 :=
  combine 2000 2000 _ _ _ join_2_48 join_2_49
theorem join_3_25 : Covers 4000 anchor38 anchor53 :=
  combine 2000 2000 _ _ _ join_2_50 join_2_51
theorem join_3_26 : Covers 4000 anchor53 (2,36697846656240001) :=
  combine 2000 2000 _ _ _ join_2_52 join_2_53
theorem join_3_27 : Covers 4000 (2,36697846656240001) anchor84 :=
  combine 2000 2000 _ _ _ join_2_54 join_2_55
theorem join_3_28 : Covers 4000 anchor84 anchor99 :=
  combine 2000 2000 _ _ _ join_2_56 join_2_57
theorem join_3_29 : Covers 4000 anchor99 (2,1) :=
  combine 2000 2000 _ _ _ join_2_58 join_2_59
theorem join_3_30 : Covers 4000 (2,1) anchor15 :=
  combine 2000 2000 _ _ _ join_2_60 join_2_61
theorem join_3_31 : Covers 4000 anchor15 anchor30 :=
  combine 2000 2000 _ _ _ join_2_62 join_2_63
theorem join_3_32 : Covers 4000 anchor30 (2,9174461664060001) :=
  combine 2000 2000 _ _ _ join_2_64 join_2_65
theorem join_3_33 : Covers 4000 (2,9174461664060001) anchor61 :=
  combine 2000 2000 _ _ _ join_2_66 join_2_67
theorem join_3_34 : Covers 4000 anchor61 anchor76 :=
  combine 2000 2000 _ _ _ join_2_68 join_2_69
theorem join_3_35 : Covers 4000 anchor76 (2,18348923328120001) :=
  combine 2000 2000 _ _ _ join_2_70 join_2_71
theorem join_3_36 : Covers 4000 (2,18348923328120001) anchor107 :=
  combine 2000 2000 _ _ _ join_2_72 join_2_73
theorem join_4_0 : Covers 8000 (2,1) anchor30 :=
  combine 4000 4000 _ _ _ join_3_0 join_3_1
theorem join_4_1 : Covers 8000 anchor30 anchor61 :=
  combine 4000 4000 _ _ _ join_3_2 join_3_3
theorem join_4_2 : Covers 8000 anchor61 (2,18348923328120001) :=
  combine 4000 4000 _ _ _ join_3_4 join_3_5
theorem join_4_3 : Covers 8000 (2,18348923328120001) anchor7 :=
  combine 4000 4000 _ _ _ join_3_6 join_3_7
theorem join_4_4 : Covers 8000 anchor7 anchor38 :=
  combine 4000 4000 _ _ _ join_3_8 join_3_9
theorem join_4_5 : Covers 8000 anchor38 (2,36697846656240001) :=
  combine 4000 4000 _ _ _ join_3_10 join_3_11
theorem join_4_6 : Covers 8000 (2,36697846656240001) anchor99 :=
  combine 4000 4000 _ _ _ join_3_12 join_3_13
theorem join_4_7 : Covers 8000 anchor99 anchor15 :=
  combine 4000 4000 _ _ _ join_3_14 join_3_15
theorem join_4_8 : Covers 8000 anchor15 (2,9174461664060001) :=
  combine 4000 4000 _ _ _ join_3_16 join_3_17
theorem join_4_9 : Covers 8000 (2,9174461664060001) anchor76 :=
  combine 4000 4000 _ _ _ join_3_18 join_3_19
theorem join_4_10 : Covers 8000 anchor76 anchor107 :=
  combine 4000 4000 _ _ _ join_3_20 join_3_21
theorem join_4_11 : Covers 8000 anchor107 (2,27523384992180001) :=
  combine 4000 4000 _ _ _ join_3_22 join_3_23
theorem join_4_12 : Covers 8000 (2,27523384992180001) anchor53 :=
  combine 4000 4000 _ _ _ join_3_24 join_3_25
theorem join_4_13 : Covers 8000 anchor53 anchor84 :=
  combine 4000 4000 _ _ _ join_3_26 join_3_27
theorem join_4_14 : Covers 8000 anchor84 (2,1) :=
  combine 4000 4000 _ _ _ join_3_28 join_3_29
theorem join_4_15 : Covers 8000 (2,1) anchor30 :=
  combine 4000 4000 _ _ _ join_3_30 join_3_31
theorem join_4_16 : Covers 8000 anchor30 anchor61 :=
  combine 4000 4000 _ _ _ join_3_32 join_3_33
theorem join_4_17 : Covers 8000 anchor61 (2,18348923328120001) :=
  combine 4000 4000 _ _ _ join_3_34 join_3_35
theorem join_4_18 : Covers 6000 (2,18348923328120001) (2,1) :=
  combine 4000 2000 _ _ _ join_3_36 join_2_74
theorem join_5_0 : Covers 16000 (2,1) anchor61 :=
  combine 8000 8000 _ _ _ join_4_0 join_4_1
theorem join_5_1 : Covers 16000 anchor61 anchor7 :=
  combine 8000 8000 _ _ _ join_4_2 join_4_3
theorem join_5_2 : Covers 16000 anchor7 (2,36697846656240001) :=
  combine 8000 8000 _ _ _ join_4_4 join_4_5
theorem join_5_3 : Covers 16000 (2,36697846656240001) anchor15 :=
  combine 8000 8000 _ _ _ join_4_6 join_4_7
theorem join_5_4 : Covers 16000 anchor15 anchor76 :=
  combine 8000 8000 _ _ _ join_4_8 join_4_9
theorem join_5_5 : Covers 16000 anchor76 (2,27523384992180001) :=
  combine 8000 8000 _ _ _ join_4_10 join_4_11
theorem join_5_6 : Covers 16000 (2,27523384992180001) anchor84 :=
  combine 8000 8000 _ _ _ join_4_12 join_4_13
theorem join_5_7 : Covers 16000 anchor84 anchor30 :=
  combine 8000 8000 _ _ _ join_4_14 join_4_15
theorem join_5_8 : Covers 16000 anchor30 (2,18348923328120001) :=
  combine 8000 8000 _ _ _ join_4_16 join_4_17
theorem join_6_0 : Covers 32000 (2,1) anchor7 :=
  combine 16000 16000 _ _ _ join_5_0 join_5_1
theorem join_6_1 : Covers 32000 anchor7 anchor15 :=
  combine 16000 16000 _ _ _ join_5_2 join_5_3
theorem join_6_2 : Covers 32000 anchor15 (2,27523384992180001) :=
  combine 16000 16000 _ _ _ join_5_4 join_5_5
theorem join_6_3 : Covers 32000 (2,27523384992180001) anchor30 :=
  combine 16000 16000 _ _ _ join_5_6 join_5_7
theorem join_6_4 : Covers 22000 anchor30 (2,1) :=
  combine 16000 6000 _ _ _ join_5_8 join_4_18
theorem join_7_0 : Covers 64000 (2,1) anchor15 :=
  combine 32000 32000 _ _ _ join_6_0 join_6_1
theorem join_7_1 : Covers 64000 anchor15 anchor30 :=
  combine 32000 32000 _ _ _ join_6_2 join_6_3
theorem join_8_0 : Covers 128000 (2,1) anchor30 :=
  combine 64000 64000 _ _ _ join_7_0 join_7_1
theorem join_9_0 : Covers 150000 (2,1) (2,1) :=
  combine 128000 22000 _ _ _ join_8_0 join_6_4
theorem full : Covers 150000 (2,1) (2,1) := join_9_0

end LucasFinite

namespace A117769Lucas

open OMA.S_oeis_a117769

abbrev modulus : ℕ := 458723083203 * 100000

def step (M : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1 + s.2) % M)

def pair (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 % M, 1 % M)
  | n+1 => step M (pair M n)

theorem pair_lucas (M n : ℕ) :
    pair M n = (lucas n % M, lucas (n+1) % M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pair, ih, step]
    rw [lucas.eq_3 n, Nat.add_comm (lucas (n+1)) (lucas n)]
    rw [← Nat.add_mod]

private theorem from_scan (n : ℕ) : LucasFinite.run n (2,1) = pair modulus n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LucasFinite.run_add n 1, ih]; rfl

theorem pair_period_end : pair modulus 150000 = (2,1) :=
  (from_scan 150000).symm.trans LucasFinite.full.1

theorem pair_periodic : Function.Periodic (pair modulus) 150000 := by
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact pair_period_end.trans (by decide : ((2,1) : ℕ × ℕ) = pair modulus 0)
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (step modulus) ih

theorem lucas_mod_period (k : ℕ) :
    lucas k % modulus = (pair modulus (k % 150000)).1 := by
  rw [pair_periodic.map_mod_nat, pair_lucas]

theorem product_smooth (x : ℕ) (hz : 0 ∉ Nat.digits 10 x) :
    A117769Fib.smooth (Nat.digits 10 x).prod := by
  intro p pp dvd
  obtain ⟨a, ha, pa⟩ := pp.prime.dvd_prod_iff.mp dvd
  have nz : a ≠ 0 := by rintro rfl; exact hz ha
  have ple := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pa
  have alt := Nat.digits_lt_base (by decide : 1 < 10) ha
  have small : ∀ q : Fin 10, q.val.Prime → A117769Fib.allowed q.val := by decide
  exact small ⟨p, by omega⟩ pp

theorem allowed_product (x : ℕ) (hz : 0 ∉ Nat.digits 10 x)
    (fib : IsFib (Nat.digits 10 x).prod) :
    (Nat.digits 10 x).prod ∈ ([1,2,3,5,8,21,144] : List ℕ) := by
  obtain ⟨n,hn⟩ := fib
  have pos : 0 < (Nat.digits 10 x).prod := List.prod_pos (fun a ha => by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hz ha)
  have sm := product_smooth x hz
  rw [hn] at pos sm ⊢
  exact A117769Fib.positive_smooth_fib pos sm

private theorem lucas_monotone : Monotone (fun k => lucas (k+1)) := by
  apply monotone_nat_of_le_succ
  intro k
  change lucas (k+1) ≤ lucas (k+2)
  rw [lucas.eq_3 k]
  omega

set_option maxRecDepth 10000 in
private theorem classify_small : ∀ i : Fin 24, 18 < lucas i.val →
    (Nat.digits 10 (lucas i.val)).prod ∈ ([1,2,3,5,8,21,144] : List ℕ) →
    0 ∈ Nat.digits 10 (lucas i.val) := by decide +kernel

theorem small_lucas (k : ℕ) (lt : lucas k < 100000) (lo : 18 < lucas k)
    (fib : IsFib (Nat.digits 10 (lucas k)).prod) : 0 ∈ Nat.digits 10 (lucas k) := by
  by_contra hz
  have upper : k < 24 := by
    by_contra! big
    have lower := lucas_monotone (show 23 ≤ k-1 by omega)
    change lucas 24 ≤ lucas ((k-1)+1) at lower
    rw [show k-1+1=k by omega] at lower
    have : 100000 ≤ lucas 24 := by decide +kernel
    omega
  exact hz (classify_small ⟨k,upper⟩ lo (allowed_product _ hz fib))

end A117769Lucas

namespace LucasFinite

theorem run_pair (r : ℕ) : run r (2,1) = A117769Lucas.pair modulus r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run_add r 1,ih]
    rfl

theorem coverage (r g : ℕ) (hr : r < 150000)
    (hg : g ∈ ([1,2,3,5,8,21,144] : List ℕ)) :
    let x := (A117769Lucas.pair (458723083203*100000) r).1
    let z := x%100000
    0 < suffixProd z → suffixProd z ∣ g →
      (9*x+100000-9*z)%458723083203 ∈ targets (g/suffixProd z) := by
  dsimp only
  intro hv hd
  apply rowOK_mem hg hv hd
  change rowOK (A117769Lucas.pair modulus r).1 = true
  rw [← run_pair r]
  exact full.2 r hr

end LucasFinite

namespace LucasSparse
open LucasDigitBridge
def amount (q : ℕ) (ps : List (ℕ × ℕ)) : ZMod q :=
  9*(ps.map (foldedContribution q 30)).sum

end LucasSparse

namespace LucasBalanced
def words : ℕ → ℕ → List (List ℕ)
  | 0, g => if g=1 then [[]] else []
  | n+1, g => (List.range 8).flatMap fun k =>
    let d := k+2
    if g%d=0 then (words n (g/d)).map (d::·) else []

def naturalPowers (q : ℕ) : List ℕ := (List.range 30).map fun j => 10^j%q

def patterns (g : ℕ) : List (List ℕ) :=
  (List.range 7).flatMap fun n => words n g

end LucasBalanced

namespace LucasAssembly

theorem suffix_length {n : ℕ} (large : 10000 ≤ n) (hz : 0 ∉ Nat.digits 10 n) :
    (Nat.digits 10 (n % 100000)).length = 5 := by
  have enough : 4 < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (b := 10) (k := 4) (by decide) n).mpr large
  rw [show 100000 = 10^5 by decide, LucasDigitBridge.suffix_digits n 5 hz, List.length_take]
  omega

theorem suffix_prod {z : ℕ} (hl : (Nat.digits 10 z).length = 5) :
    (Nat.digits 10 z).prod = (z%10)*(z/10%10)*(z/100%10)*(z/1000%10)*(z/10000%10) := by
  have low : 10000 ≤ z := (Nat.lt_digits_length_iff (b := 10) (k := 4) (by decide) z).mp (by omega)
  have high : z < 100000 := (Nat.digits_length_le_iff (b := 10) (k := 5) (by decide) z).mp (by omega)
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z ≠ 0),
    Nat.digits_eq_cons_digits_div (by decide) (by omega : z/10 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z/100 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z/1000 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_of_lt 10 (z/10000) (by omega) (by omega), Nat.mod_eq_of_lt (by omega : z/10000 < 10)]
  simp [mul_assoc]

theorem target_cast {q x z : ℕ} (zx : z ≤ x) :
    (((9*x+100000-9*z)%q : ℕ) : ZMod q) = 9*(x:ZMod q) + 100000 - 9*(z:ZMod q) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast
  rfl

end LucasAssembly

namespace LucasMask

def rot (m s b : ℕ) : ℕ := ((b <<< s) &&& ((1 <<< m)-1)) ||| (b >>> (m-s))

theorem rot_hit {m s b i : ℕ} (hm : 0 < m) (hs : s < m) (hi : i < m)
    (hb : b.testBit i = true) : (rot m s b).testBit ((s+i)%m) = true := by
  unfold rot
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases h : s+i < m
  · left
    rw [Nat.mod_eq_of_lt h, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft]
    simp [h, hb]
  · right
    have lo : m ≤ s+i := by omega
    have rem_lt : s+i-m < m := by omega
    rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt rem_lt, Nat.testBit_shiftRight,
      show m-s+(s+i-m)=i by omega]
    exact hb

theorem subset_hit {a b i : ℕ} (h : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have eq := congrArg (fun z : ℕ => z.testBit i) h
  simpa [Nat.testBit_and, ha] using eq

end LucasMask

namespace LucasMask

abbrev goals : List ℕ := [1,2,3,4,6,8,9,12,18,24,36,72]

def valid (m G : ℕ) (table : ℕ → ℕ) : Prop :=
  (∀ e : Fin 30, (table 1).testBit (10^e.val % m) = true) ∧
  ∀ h d : ℕ, h ∈ goals → h ∣ G → 2 ≤ d → d ≤ 9 → d ∣ h → ∀ e : Fin 30,
    let s := (9*(d-1)*10^e.val)%m
    rot m s (table (h/d)) &&& table h = rot m s (table (h/d))

theorem quotient_goal {h d : ℕ} (hh : h ∈ goals) (hd : d ∣ h) : h/d ∈ goals := by
  have into : ∀ k ∈ goals, k ∣ 72 := by decide
  have back : ∀ k : Fin 73, k.val ∣ 72 → k.val ∈ goals := by decide +kernel
  have hk := (Nat.div_dvd_of_dvd hd).trans (into h hh)
  have bound := Nat.le_of_dvd (by decide : 0 < 72) hk
  exact back ⟨h/d, by omega⟩ hk

private def total (j : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 10^(j%30)
  | a :: ps => 9*(a.1-1)*10^(a.2%30) + total j ps

private theorem total_cast (m j : ℕ) (ps : List (ℕ × ℕ)) :
    ((total j ps : ℕ) : ZMod m) = (10:ZMod m)^(j%30) + LucasSparse.amount m ps := by
  induction ps with
  | nil => simp [total, LucasSparse.amount]
  | cons a ps ih =>
    rw [total, Nat.cast_add, ih]
    simp [LucasSparse.amount, LucasDigitBridge.foldedContribution]
    ring

private theorem total_hit {m G j : ℕ} {table : ℕ → ℕ} (hm : 0 < m) (v : valid m G table)
    (ps : List (ℕ × ℕ)) (hg : (ps.map Prod.fst).prod ∈ goals)
    (hG : (ps.map Prod.fst).prod ∣ G) (hd : ∀ a ∈ ps, 2 ≤ a.1 ∧ a.1 ≤ 9) :
    (table (ps.map Prod.fst).prod).testBit (total j ps % m) = true := by
  induction ps with
  | nil => exact v.1 ⟨j%30, Nat.mod_lt _ (by decide)⟩
  | cons a ps ih =>
    let g := (ps.map Prod.fst).prod
    have da := hd a (by simp)
    have pos : 0 < a.1 := by omega
    change a.1*g ∈ goals at hg
    change a.1*g ∣ G at hG
    have dd : a.1 ∣ a.1*g := dvd_mul_right _ _
    have div : (a.1*g)/a.1 = g := Nat.mul_div_cancel_left _ pos
    have tailg := quotient_goal hg dd
    rw [div] at tailg
    have prev := ih tailg ((dvd_mul_left g a.1).trans hG) (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    let e : Fin 30 := ⟨a.2%30, Nat.mod_lt _ (by decide)⟩
    have edge := v.2 (a.1*g) a.1 hg hG da.1 da.2 dd e
    dsimp only at edge
    rw [div] at edge
    have lifted := subset_hit edge (rot_hit hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) prev)
    change (table (a.1*g)).testBit ((9*(a.1-1)*10^(a.2%30) + total j ps)%m) = true
    rw [Nat.add_mod]
    exact lifted

theorem hit_of_sparse {m G target g j : ℕ} {table : ℕ → ℕ}
    (hm : 0 < m) (v : valid m G table) (ps : List (ℕ × ℕ))
    (hgo : g ∈ goals) (hG : g ∣ G) (hg : (ps.map Prod.fst).prod = g)
    (hd : ∀ p ∈ ps.map Prod.fst, 2 ≤ p ∧ p ≤ 9)
    (ht : (target : ZMod m) = (10 : ZMod m)^(j%30) + LucasSparse.amount m ps) :
    (table g).testBit (target%m) = true := by
  subst g
  have eq := congrArg ZMod.val (ht.trans (total_cast m j ps).symm)
  rw [ZMod.val_natCast, ZMod.val_natCast] at eq
  rw [eq]
  exact total_hit hm v ps hgo hG (fun a ha => hd _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

end LucasMask

namespace LucasMaskCalc

def rot (m s b : ℕ) : ℕ := ((b <<< s) &&& ((1 <<< m)-1)) ||| (b >>> (m-s))
def bits (f : ℕ → ℕ) : ℕ := (List.range 30).foldl (fun z i => z ||| f i) 0
def seed (m : ℕ) := bits fun i => 1 <<< (10^i%m)
def sweep (m d b : ℕ) := bits fun i => rot m ((9*(d-1)*10^i)%m) b
def b1 (m : ℕ) : ℕ := seed m
def b2 (m : ℕ) : ℕ := sweep m 2 (b1 m)
def b3 (m : ℕ) : ℕ := sweep m 3 (b1 m)
def b4 (m : ℕ) : ℕ := sweep m 2 (b2 m) ||| sweep m 4 (b1 m)
def b6 (m : ℕ) : ℕ := sweep m 2 (b3 m) ||| sweep m 3 (b2 m) ||| sweep m 6 (b1 m)
def b8 (m : ℕ) : ℕ := sweep m 2 (b4 m) ||| sweep m 4 (b2 m) ||| sweep m 8 (b1 m)
def b9 (m : ℕ) : ℕ := sweep m 3 (b3 m) ||| sweep m 9 (b1 m)
def b12 (m : ℕ) : ℕ := sweep m 2 (b6 m) ||| sweep m 3 (b4 m) ||| sweep m 4 (b3 m) ||| sweep m 6 (b2 m)
def b18 (m : ℕ) : ℕ := sweep m 2 (b9 m) ||| sweep m 3 (b6 m) ||| sweep m 6 (b3 m) ||| sweep m 9 (b2 m)
def b24 (m : ℕ) : ℕ := sweep m 2 (b12 m) ||| sweep m 3 (b8 m) ||| sweep m 4 (b6 m) ||| sweep m 6 (b4 m) ||| sweep m 8 (b3 m)
def b36 (m : ℕ) : ℕ := sweep m 2 (b18 m) ||| sweep m 3 (b12 m) ||| sweep m 4 (b9 m) ||| sweep m 6 (b6 m) ||| sweep m 9 (b4 m)
def b72 (m : ℕ) : ℕ := sweep m 2 (b36 m) ||| sweep m 3 (b24 m) ||| sweep m 4 (b18 m) ||| sweep m 6 (b12 m) ||| sweep m 8 (b9 m) ||| sweep m 9 (b8 m)

def table (m : ℕ) : ℕ → ℕ
  | 1 => b1 m
  | 2 => b2 m
  | 3 => b3 m
  | 4 => b4 m
  | 6 => b6 m
  | 8 => b8 m
  | 9 => b9 m
  | 12 => b12 m
  | 18 => b18 m
  | 24 => b24 m
  | 36 => b36 m
  | 72 => b72 m
  | _ => 0
end LucasMaskCalc

namespace LucasMaskCalc
private theorem fold_start (l : List ℕ) (f : ℕ → ℕ) (z i : ℕ) (hi : z.testBit i = true) :
    (l.foldl (fun v n => v ||| f n) z).testBit i = true := by
  induction l generalizing z with
  | nil => exact hi
  | cons a l ih => exact ih _ (by simp [Nat.testBit_or, hi])

private theorem fold_member (l : List ℕ) (f : ℕ → ℕ) (z i e : ℕ) (he : e ∈ l)
    (hit : (f e).testBit i = true) : (l.foldl (fun v n => v ||| f n) z).testBit i = true := by
  induction l generalizing z with
  | nil => simp at he
  | cons a l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact fold_start l f _ _ (by simp [Nat.testBit_or,hit])
    · exact ih _ he

private theorem seed_hit (m : ℕ) (e : Fin 30) : (seed m).testBit (10^e.val%m) = true := by
  unfold seed bits
  apply fold_member (List.range 30) (fun i => (1:ℕ) <<< (10^i%m)) 0 (10^e.val%m) e.val (List.mem_range.mpr e.isLt)
  simp [Nat.one_shiftLeft]

private theorem sweep_hit (m d b i : ℕ) (e : Fin 30)
    (hi : (LucasMask.rot m ((9*(d-1)*10^e.val)%m) b).testBit i = true) :
    (sweep m d b).testBit i = true := by
  unfold sweep bits
  exact fold_member (List.range 30) (fun j => rot m ((9*(d-1)*10^j)%m) b) 0 i e.val (List.mem_range.mpr e.isLt) hi

theorem step_valid (m h d : ℕ) (hh : h ∈ ([1,2,3,4,6,8,9,12,18,24,36,72]:List ℕ))
    (lo : 2 ≤ d) (hi : d ≤ 9) (div : d ∣ h) (e : Fin 30) :
    let a := LucasMask.rot m ((9*(d-1)*10^e.val)%m) (table m (h/d)); a &&& table m h = a := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hit : (LucasMask.rot m ((9*(d-1)*10^e.val)%m) (table m (h/d))).testBit i with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    have lifted := sweep_hit m d (table m (h/d)) i e hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := Nat.le_of_dvd (by decide : 0 < 1) div
      omega
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 2 → v.val = 2 := by decide
      have hh2 : d = 2 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl
      · change (sweep m 2 (b1 m)).testBit i = true at lifted
        change (b2 m).testBit i = true
        simp only [b2, lifted]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 3 → v.val = 3 := by decide
      have hh2 : d = 3 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl
      · change (sweep m 3 (b1 m)).testBit i = true at lifted
        change (b3 m).testBit i = true
        simp only [b3, lifted]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 4 → v.val = 2 ∨ v.val = 4 := by decide
      have hh2 : d = 2 ∨ d = 4 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl
      · change (sweep m 2 (b2 m)).testBit i = true at lifted
        change (b4 m).testBit i = true
        simp only [b4, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 4 (b1 m)).testBit i = true at lifted
        change (b4 m).testBit i = true
        simp only [b4, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 6 → v.val = 2 ∨ v.val = 3 ∨ v.val = 6 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 6 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl
      · change (sweep m 2 (b3 m)).testBit i = true at lifted
        change (b6 m).testBit i = true
        simp only [b6, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b2 m)).testBit i = true at lifted
        change (b6 m).testBit i = true
        simp only [b6,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b1 m)).testBit i = true at lifted
        change (b6 m).testBit i = true
        simp only [b6, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 8 → v.val = 2 ∨ v.val = 4 ∨ v.val = 8 := by decide
      have hh2 : d = 2 ∨ d = 4 ∨ d = 8 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl
      · change (sweep m 2 (b4 m)).testBit i = true at lifted
        change (b8 m).testBit i = true
        simp only [b8, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 4 (b2 m)).testBit i = true at lifted
        change (b8 m).testBit i = true
        simp only [b8,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 8 (b1 m)).testBit i = true at lifted
        change (b8 m).testBit i = true
        simp only [b8, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 9 → v.val = 3 ∨ v.val = 9 := by decide
      have hh2 : d = 3 ∨ d = 9 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl
      · change (sweep m 3 (b3 m)).testBit i = true at lifted
        change (b9 m).testBit i = true
        simp only [b9, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 9 (b1 m)).testBit i = true at lifted
        change (b9 m).testBit i = true
        simp only [b9, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 12 → v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 6 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl | rfl
      · change (sweep m 2 (b6 m)).testBit i = true at lifted
        change (b12 m).testBit i = true
        simp only [b12, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b4 m)).testBit i = true at lifted
        change (b12 m).testBit i = true
        simp only [b12,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 4 (b3 m)).testBit i = true at lifted
        change (b12 m).testBit i = true
        simp only [b12,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b2 m)).testBit i = true at lifted
        change (b12 m).testBit i = true
        simp only [b12, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 18 → v.val = 2 ∨ v.val = 3 ∨ v.val = 6 ∨ v.val = 9 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl | rfl
      · change (sweep m 2 (b9 m)).testBit i = true at lifted
        change (b18 m).testBit i = true
        simp only [b18, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b6 m)).testBit i = true at lifted
        change (b18 m).testBit i = true
        simp only [b18,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b3 m)).testBit i = true at lifted
        change (b18 m).testBit i = true
        simp only [b18,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 9 (b2 m)).testBit i = true at lifted
        change (b18 m).testBit i = true
        simp only [b18, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 24 → v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 6 ∨ v.val = 8 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl | rfl | rfl
      · change (sweep m 2 (b12 m)).testBit i = true at lifted
        change (b24 m).testBit i = true
        simp only [b24, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b8 m)).testBit i = true at lifted
        change (b24 m).testBit i = true
        simp only [b24,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 4 (b6 m)).testBit i = true at lifted
        change (b24 m).testBit i = true
        simp only [b24,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b4 m)).testBit i = true at lifted
        change (b24 m).testBit i = true
        simp only [b24,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 8 (b3 m)).testBit i = true at lifted
        change (b24 m).testBit i = true
        simp only [b24, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 36 → v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 6 ∨ v.val = 9 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 9 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl | rfl | rfl
      · change (sweep m 2 (b18 m)).testBit i = true at lifted
        change (b36 m).testBit i = true
        simp only [b36, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b12 m)).testBit i = true at lifted
        change (b36 m).testBit i = true
        simp only [b36,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 4 (b9 m)).testBit i = true at lifted
        change (b36 m).testBit i = true
        simp only [b36,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b6 m)).testBit i = true at lifted
        change (b36 m).testBit i = true
        simp only [b36,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 9 (b4 m)).testBit i = true at lifted
        change (b36 m).testBit i = true
        simp only [b36, Nat.testBit_or, lifted, Bool.or_true]
    · have opts : ∀ v : Fin 10, 2 ≤ v.val → v.val ∣ 72 → v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 6 ∨ v.val = 8 ∨ v.val = 9 := by decide
      have hh2 : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 := opts ⟨d,by omega⟩ lo div
      rcases hh2 with rfl | rfl | rfl | rfl | rfl | rfl
      · change (sweep m 2 (b36 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72, Nat.testBit_or, lifted, Bool.true_or]
      · change (sweep m 3 (b24 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 4 (b18 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 6 (b12 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 8 (b9 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72,Nat.testBit_or,lifted,Bool.or_true,Bool.true_or]
      · change (sweep m 9 (b8 m)).testBit i = true at lifted
        change (b72 m).testBit i = true
        simp only [b72, Nat.testBit_or, lifted, Bool.or_true]

theorem seed_valid (m : ℕ) (e : Fin 30) : (table m 1).testBit (10^e.val%m)=true := seed_hit m e
theorem all_tables (m g : ℕ) : LucasMask.valid m g (table m) := by
  constructor
  · exact seed_valid m
  · intro h d hh _hd lo hi div e
    exact step_valid m h d hh lo hi div e

end LucasMaskCalc

namespace LucasMaskRows
def ts1_7 : List ℕ := [2396800, 8723814400, 56794850875, 71066995426, 100695206395, 108985829050, 140238257887, 155523493594, 157621184056, 271881382654, 303199494409, 358393894516, 358394650516, 359932059991, 359932110391, 398927896003, 449999173603, 458722304803, 458722506403, 458722808803, 458723010403, 458723060803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok1_7 : (ts1_7).all (fun t => !(LucasMaskCalc.b1 7).testBit (t%7)) = true := by rfl
def ts1_11 : List ℕ := [13600, 56800, 2252800, 2260000, 114659200, 114673600, 486042400, 1272332800, 1272800800, 8723807200, 8723879200, 36955043200, 36955050400, 56794786075, 56795009275, 56795218075, 71067463426, 77364607780, 77364614980, 96749272000, 96749336800, 96749524000, 108985685050, 108985692250, 114344147341, 140238725887, 157621119256, 157621371256, 200897810371, 200898335971, 202243422610, 202243681810, 271881065854, 271881137854, 294537451546, 294538099546, 294538149946, 295827233599, 295827298399, 295827485599, 303199487209, 303199559209, 303199580809, 323395945606, 343719770689, 343719799489, 343719914689, 358394391316, 358394578516, 358394607316, 358519470427, 359931411991, 398927831203, 398928263203, 409837751200, 409837780000, 409837895200, 410032385479, 410032414279, 410032479079, 440978069701, 441890594560, 441891242560, 441891292960, 455390576803, 458712635203, 458712707203, 458722189603, 458722362403, 458722614403, 458722672003, 458722700803, 458722744003, 458722765603, 458722780003, 458722801603, 458722902403, 458722981603, 458722988803, 458722996003, 458723003203, 458723017603, 458723039203, 458723068003, 458723082403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok1_11 : (ts1_11).all (fun t => !(LucasMaskCalc.b1 11).testBit (t%11)) = true := by rfl
def ts1_31 : List ℕ := [8723900800, 256479370993, 343719864289, 409837844800, 458722261603]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok1_31 : (ts1_31).all (fun t => !(LucasMaskCalc.b1 31).testBit (t%31)) = true := by rfl
def ts1_41 : List ℕ := [485516800, 101187255214, 398928054403, 410032529479, 458722816003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok1_41 : (ts1_41).all (fun t => !(LucasMaskCalc.b1 41).testBit (t%41)) = true := by rfl
def ts2_11 : List ℕ := [114587200, 485876800, 486157600, 1272728800, 46725765148, 46725772348, 56795210875, 56795398075, 71067391426, 96749516800, 96749567200, 114344327341, 140238653887, 157621364056, 157621414456, 200898451171, 202243602610, 202866999247, 206060046958, 271881173854, 271881245854, 295827478399, 295827528799, 323396377606, 323396392006, 358393930516, 358394182516, 358394643316, 358519902427, 358519916827, 368955554887, 398928256003, 398928443203, 410032378279, 440978249701, 455390756803, 458722297603, 458722592803, 458722664803, 458722909603, 458722960003, 458722981603, 458722988803, 458723010403, 458723039203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_11 : (ts2_11).all (fun t => !(LucasMaskCalc.b2 11).testBit (t%11)) = true := by rfl
def ts2_31 : List ℕ := [200898170371]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_31 : (ts2_31).all (fun t => !(LucasMaskCalc.b2 31).testBit (t%31)) = true := by rfl
def ts2_41 : List ℕ := [71067456226, 96749423200, 96749452000, 157621299256, 295827384799, 295827413599, 358394571316, 380867255704, 398928191203, 435883595203, 458722045603, 458722340803, 458722924003, 458723053603, 458723075203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_41 : (ts2_41).all (fun t => !(LucasMaskCalc.b2 41).testBit (t%41)) = true := by rfl
def ts2_77 : List ℕ := [140238005887]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_77 : (ts2_77).all (fun t => !(LucasMaskCalc.b2 77).testBit (t%77)) = true := by rfl
def ts2_1271 : List ℕ := [1272080800, 157621270456, 271880921854, 343719763489, 368955547687, 409837744000, 458722369603, 458722895203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_1271 : (ts2_1271).all (fun t => !(LucasMaskCalc.b2 1271).testBit (t%1271)) = true := by rfl
def ts2_1687 : List ℕ := [71066743426, 140238718687, 458722362403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_1687 : (ts2_1687).all (fun t => !(LucasMaskCalc.b2 1687).testBit (t%1687)) = true := by rfl
def ts2_2161 : List ℕ := [1272793600, 56795146075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok2_2161 : (ts2_2161).all (fun t => !(LucasMaskCalc.b2 2161).testBit (t%2161)) = true := by rfl
def ts3_11 : List ℕ := [2432800, 2440000, 485689600, 56795369275, 71067355426, 108985865050, 108985872250, 253293148000, 271880734654, 271881101854, 294537991546, 323396305606, 343719511489, 358519830427, 359931951991, 398928414403, 409837492000, 410032565479, 441891134560, 458722225603, 458722456003, 458722772803, 458722852003, 458722902403, 458722974403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok3_11 : (ts3_11).all (fun t => !(LucasMaskCalc.b3 11).testBit (t%11)) = true := by rfl
def ts3_41 : List ℕ := [101187435214, 271881317854, 343719950689, 358394045716, 358394362516, 358394434516, 409837931200, 458722441603, 458722844803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok3_41 : (ts3_41).all (fun t => !(LucasMaskCalc.b3 41).testBit (t%41)) = true := by rfl
def ts3_1271 : List ℕ := [1272692800, 140238617887, 410032126279, 458721858403, 458722412803, 458723082403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok3_1271 : (ts3_1271).all (fun t => !(LucasMaskCalc.b3 1271).testBit (t%1271)) = true := by rfl
def ts3_1687 : List ℕ := [200897983171]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok3_1687 : (ts3_1687).all (fun t => !(LucasMaskCalc.b3 1687).testBit (t%1687)) = true := by rfl
def ts4_11 : List ℕ := [27092800, 486056800, 56795297275, 253293328000, 271881382654, 357535646389, 396401582458, 398928436003, 458722038403, 458723039203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_11 : (ts4_11).all (fun t => !(LucasMaskCalc.b4 11).testBit (t%11)) = true := by rfl
def ts4_41 : List ℕ := [398928486403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_41 : (ts4_41).all (fun t => !(LucasMaskCalc.b4 41).testBit (t%41)) = true := by rfl
def ts4_77 : List ℕ := [458722506403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_77 : (ts4_77).all (fun t => !(LucasMaskCalc.b4 77).testBit (t%77)) = true := by rfl
def ts4_451 : List ℕ := [200898350371]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_451 : (ts4_451).all (fun t => !(LucasMaskCalc.b4 451).testBit (t%451)) = true := by rfl
def ts4_1271 : List ℕ := [56795326075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_1271 : (ts4_1271).all (fun t => !(LucasMaskCalc.b4 1271).testBit (t%1271)) = true := by rfl
def ts4_7471 : List ℕ := [486150400, 271880914654]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_7471 : (ts4_7471).all (fun t => !(LucasMaskCalc.b4 7471).testBit (t%7471)) = true := by rfl
def ts4_8897 : List ℕ := [485437600]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_8897 : (ts4_8897).all (fun t => !(LucasMaskCalc.b4 8897).testBit (t%8897)) = true := by rfl
def ts4_9881 : List ℕ := [157621263256, 200898235171, 398928371203, 458722888003, 458723082403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_9881 : (ts4_9881).all (fun t => !(LucasMaskCalc.b4 9881).testBit (t%9881)) = true := by rfl
def ts4_13981 : List ℕ := [56795441275]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_13981 : (ts4_13981).all (fun t => !(LucasMaskCalc.b4 13981).testBit (t%13981)) = true := by rfl
def ts4_15127 : List ℕ := [200898443971, 358394225716, 398928342403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_15127 : (ts4_15127).all (fun t => !(LucasMaskCalc.b4 15127).testBit (t%15127)) = true := by rfl
def ts4_18557 : List ℕ := [458722636003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_18557 : (ts4_18557).all (fun t => !(LucasMaskCalc.b4 18557).testBit (t%18557)) = true := by rfl
def ts4_23771 : List ℕ := [56795390875, 96749416000, 295827377599]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_23771 : (ts4_23771).all (fun t => !(LucasMaskCalc.b4 23771).testBit (t%23771)) = true := by rfl
def ts4_52297 : List ℕ := [485941600, 200897731171]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok4_52297 : (ts4_52297).all (fun t => !(LucasMaskCalc.b4 52297).testBit (t%52297)) = true := by rfl
def ts6_77 : List ℕ := [458722405603]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_77 : (ts6_77).all (fun t => !(LucasMaskCalc.b6 77).testBit (t%77)) = true := by rfl
def ts6_451 : List ℕ := [6400, 1272620800, 140238545887, 271881353854, 458722218403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_451 : (ts6_451).all (fun t => !(LucasMaskCalc.b6 451).testBit (t%451)) = true := by rfl
def ts6_1271 : List ℕ := [358394470516]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_1271 : (ts6_1271).all (fun t => !(LucasMaskCalc.b6 1271).testBit (t%1271)) = true := by rfl
def ts6_2387 : List ℕ := [114767200]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_2387 : (ts6_2387).all (fun t => !(LucasMaskCalc.b6 2387).testBit (t%2387)) = true := by rfl
def ts6_7471 : List ℕ := [157621011256]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_7471 : (ts6_7471).all (fun t => !(LucasMaskCalc.b6 7471).testBit (t%7471)) = true := by rfl
def ts6_8897 : List ℕ := [295827564799, 343719943489, 409837924000]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_8897 : (ts6_8897).all (fun t => !(LucasMaskCalc.b6 8897).testBit (t%8897)) = true := by rfl
def ts6_13981 : List ℕ := [458722880803, 458722952803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_13981 : (ts6_13981).all (fun t => !(LucasMaskCalc.b6 13981).testBit (t%13981)) = true := by rfl
def ts6_15127 : List ℕ := [157621450456, 271881281854, 358394405716, 410032558279, 458722477603]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_15127 : (ts6_15127).all (fun t => !(LucasMaskCalc.b6 15127).testBit (t%15127)) = true := by rfl
def ts6_18557 : List ℕ := [458722636003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_18557 : (ts6_18557).all (fun t => !(LucasMaskCalc.b6 18557).testBit (t%18557)) = true := by rfl
def ts6_23771 : List ℕ := [96749164000]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_23771 : (ts6_23771).all (fun t => !(LucasMaskCalc.b6 23771).testBit (t%23771)) = true := by rfl
def ts6_52297 : List ℕ := [71067283426, 96749603200, 358394542516, 458722628803, 458722816003, 458722844803, 458722902403, 458723075203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_52297 : (ts6_52297).all (fun t => !(LucasMaskCalc.b6 52297).testBit (t%52297)) = true := by rfl
def ts6_66991 : List ℕ := [271881094654, 358394218516]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_66991 : (ts6_66991).all (fun t => !(LucasMaskCalc.b6 66991).testBit (t%66991)) = true := by rfl
def ts6_69167 : List ℕ := [253293508000, 295827125599]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok6_69167 : (ts6_69167).all (fun t => !(LucasMaskCalc.b6 69167).testBit (t%69167)) = true := by rfl
end LucasMaskRows

namespace LucasMaskRows
def ts8_23771 : List ℕ := [458723068003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_23771 : (ts8_23771).all (fun t => !(LucasMaskCalc.b8 23771).testBit (t%23771)) = true := by rfl
def ts8_69167 : List ℕ := [319773588544]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_69167 : (ts8_69167).all (fun t => !(LucasMaskCalc.b8 69167).testBit (t%69167)) = true := by rfl
def ts8_82181 : List ℕ := [485984800, 358394657716, 458722434403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_82181 : (ts8_82181).all (fun t => !(LucasMaskCalc.b8 82181).testBit (t%82181)) = true := by rfl
def ts8_97867 : List ℕ := [271880662654, 271881375454]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_97867 : (ts8_97867).all (fun t => !(LucasMaskCalc.b8 97867).testBit (t%97867)) = true := by rfl
def ts8_108691 : List ℕ := [56795290075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_108691 : (ts8_108691).all (fun t => !(LucasMaskCalc.b8 108691).testBit (t%108691)) = true := by rfl
def ts8_166397 : List ℕ := [271881310654]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_166397 : (ts8_166397).all (fun t => !(LucasMaskCalc.b8 166397).testBit (t%166397)) = true := by rfl
def ts8_306311 : List ℕ := [398928335203, 458721786403, 458722499203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_306311 : (ts8_306311).all (fun t => !(LucasMaskCalc.b8 306311).testBit (t%306311)) = true := by rfl
def ts8_468937 : List ℕ := [200898278371]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok8_468937 : (ts8_468937).all (fun t => !(LucasMaskCalc.b8 468937).testBit (t%468937)) = true := by rfl
def ts9_11 : List ℕ := [486049600, 294538171546, 358394398516, 359932131991, 441891314560, 458723082403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_11 : (ts9_11).all (fun t => !(LucasMaskCalc.b9 11).testBit (t%11)) = true := by rfl
def ts9_41 : List ℕ := [96749344000, 295827305599, 398927903203, 458723024803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_41 : (ts9_41).all (fun t => !(LucasMaskCalc.b9 41).testBit (t%41)) = true := by rfl
def ts9_451 : List ℕ := [343719871489, 409837852000, 458722808803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_451 : (ts9_451).all (fun t => !(LucasMaskCalc.b9 451).testBit (t%451)) = true := by rfl
def ts9_7471 : List ℕ := [358394614516, 458722772803, 458722816003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_7471 : (ts9_7471).all (fun t => !(LucasMaskCalc.b9 7471).testBit (t%7471)) = true := by rfl
def ts9_9881 : List ℕ := [157621191256, 200898343171]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_9881 : (ts9_9881).all (fun t => !(LucasMaskCalc.b9 9881).testBit (t%9881)) = true := by rfl
def ts9_15127 : List ℕ := [410032486279]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_15127 : (ts9_15127).all (fun t => !(LucasMaskCalc.b9 15127).testBit (t%15127)) = true := by rfl
def ts9_52297 : List ℕ := [56794858075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok9_52297 : (ts9_52297).all (fun t => !(LucasMaskCalc.b9 52297).testBit (t%52297)) = true := by rfl
def ts12_97867 : List ℕ := [271881274654]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_97867 : (ts12_97867).all (fun t => !(LucasMaskCalc.b12 97867).testBit (t%97867)) = true := by rfl
def ts12_108691 : List ℕ := [486121600, 295827557599]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_108691 : (ts12_108691).all (fun t => !(LucasMaskCalc.b12 108691).testBit (t%108691)) = true := by rfl
def ts12_166397 : List ℕ := [157621443256, 458722398403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_166397 : (ts12_166397).all (fun t => !(LucasMaskCalc.b12 166397).testBit (t%166397)) = true := by rfl
def ts12_306311 : List ℕ := [56795038075, 200898271171, 458723068003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_306311 : (ts12_306311).all (fun t => !(LucasMaskCalc.b12 306311).testBit (t%306311)) = true := by rfl
def ts12_468937 : List ℕ := [358394585716, 398928522403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_468937 : (ts12_468937).all (fun t => !(LucasMaskCalc.b12 468937).testBit (t%468937)) = true := by rfl
def ts12_520801 : List ℕ := [96749596000, 200898415171, 398928083203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_520801 : (ts12_520801).all (fun t => !(LucasMaskCalc.b12 520801).testBit (t%520801)) = true := by rfl
def ts12_575267 : List ℕ := [253293688000]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_575267 : (ts12_575267).all (fun t => !(LucasMaskCalc.b12 575267).testBit (t%575267)) = true := by rfl
def ts12_736901 : List ℕ := [485977600, 56795477275]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_736901 : (ts12_736901).all (fun t => !(LucasMaskCalc.b12 736901).testBit (t%736901)) = true := by rfl
def ts12_760837 : List ℕ := [458722996003]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok12_760837 : (ts12_760837).all (fun t => !(LucasMaskCalc.b12 760837).testBit (t%760837)) = true := by rfl
def ts18_82181 : List ℕ := [56795218075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_82181 : (ts18_82181).all (fun t => !(LucasMaskCalc.b18 82181).testBit (t%82181)) = true := by rfl
def ts18_108691 : List ℕ := [1272800800]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_108691 : (ts18_108691).all (fun t => !(LucasMaskCalc.b18 108691).testBit (t%108691)) = true := by rfl
def ts18_166397 : List ℕ := [358394650516]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_166397 : (ts18_166397).all (fun t => !(LucasMaskCalc.b18 166397).testBit (t%166397)) = true := by rfl
def ts18_306311 : List ℕ := [96749524000, 295827485599]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_306311 : (ts18_306311).all (fun t => !(LucasMaskCalc.b18 306311).testBit (t%306311)) = true := by rfl
def ts18_468937 : List ℕ := [71067463426, 140238725887, 157621371256]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_468937 : (ts18_468937).all (fun t => !(LucasMaskCalc.b18 468937).testBit (t%468937)) = true := by rfl
def ts18_520801 : List ℕ := [398928263203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_520801 : (ts18_520801).all (fun t => !(LucasMaskCalc.b18 520801).testBit (t%520801)) = true := by rfl
def ts18_575267 : List ℕ := [458722988803, 458722996003, 458723082403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_575267 : (ts18_575267).all (fun t => !(LucasMaskCalc.b18 575267).testBit (t%575267)) = true := by rfl
def ts18_620207 : List ℕ := [358394578516, 458723060803]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok18_620207 : (ts18_620207).all (fun t => !(LucasMaskCalc.b18 620207).testBit (t%620207)) = true := by rfl
end LucasMaskRows

namespace LucasMaskRows
def ts24_3369421 : List ℕ := [200898458371]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok24_3369421 : (ts24_3369421).all (fun t => !(LucasMaskCalc.b24 3369421).testBit (t%3369421)) = true := by rfl
def ts24_3645607 : List ℕ := [486164800, 319773768544, 458722326403]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok24_3645607 : (ts24_3645607).all (fun t => !(LucasMaskCalc.b24 3645607).testBit (t%3645607)) = true := by rfl
def ts24_5158307 : List ℕ := [271881202654, 398928515203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok24_5158307 : (ts24_5158307).all (fun t => !(LucasMaskCalc.b24 5158307).testBit (t%5158307)) = true := by rfl
def ts24_6822277 : List ℕ := [56795470075]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok24_6822277 : (ts24_6822277).all (fun t => !(LucasMaskCalc.b24 6822277).testBit (t%6822277)) = true := by rfl
def ts36_3645607 : List ℕ := [486157600, 200898451171]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok36_3645607 : (ts36_3645607).all (fun t => !(LucasMaskCalc.b36 3645607).testBit (t%3645607)) = true := by rfl
def ts36_21352841 : List ℕ := [56795398075, 398928443203]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem ok36_21352841 : (ts36_21352841).all (fun t => !(LucasMaskCalc.b36 21352841).testBit (t%21352841)) = true := by rfl
end LucasMaskRows

namespace LucasMaskRows
private def good (g t : ℕ) := ∃ m : ℕ, 0 < m ∧ m ∣ 458723083203 ∧ (LucasMaskCalc.table m g).testBit (t%m)=false
private def covers (g : ℕ) (l : List ℕ) := ∀ t ∈ l, good g t
private theorem cat {g : ℕ} {a b : List ℕ} (ha : covers g a) (hb : covers g b) : covers g (a++b) := by
  intro t ht; rcases List.mem_append.mp ht with h | h; exact ha _ h; exact hb _ h
private theorem v1_7 : covers 1 ts1_7 := by
  intro t ht
  exact ⟨7,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok1_7 t ht⟩
private theorem v1_11 : covers 1 ts1_11 := by
  intro t ht
  exact ⟨11,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok1_11 t ht⟩
private theorem v1_31 : covers 1 ts1_31 := by
  intro t ht
  exact ⟨31,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok1_31 t ht⟩
private theorem v1_41 : covers 1 ts1_41 := by
  intro t ht
  exact ⟨41,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok1_41 t ht⟩
private theorem all1 : covers 1 (LucasFinite.targets 1) := by
  have sub : ∀ t ∈ LucasFinite.targets 1, t ∈ (ts1_7 ++ ts1_11 ++ ts1_31 ++ ts1_41) := by decide +kernel
  intro t ht
  exact (cat (cat (cat v1_7 v1_11) v1_31) v1_41) t (sub t ht)
private theorem v2_11 : covers 2 ts2_11 := by
  intro t ht
  exact ⟨11,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_11 t ht⟩
private theorem v2_31 : covers 2 ts2_31 := by
  intro t ht
  exact ⟨31,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_31 t ht⟩
private theorem v2_41 : covers 2 ts2_41 := by
  intro t ht
  exact ⟨41,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_41 t ht⟩
private theorem v2_77 : covers 2 ts2_77 := by
  intro t ht
  exact ⟨77,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_77 t ht⟩
private theorem v2_1271 : covers 2 ts2_1271 := by
  intro t ht
  exact ⟨1271,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_1271 t ht⟩
private theorem v2_1687 : covers 2 ts2_1687 := by
  intro t ht
  exact ⟨1687,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_1687 t ht⟩
private theorem v2_2161 : covers 2 ts2_2161 := by
  intro t ht
  exact ⟨2161,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok2_2161 t ht⟩
private theorem all2 : covers 2 (LucasFinite.targets 2) := by
  have sub : ∀ t ∈ LucasFinite.targets 2, t ∈ (ts2_11 ++ ts2_31 ++ ts2_41 ++ ts2_77 ++ ts2_1271 ++ ts2_1687 ++ ts2_2161) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat v2_11 v2_31) v2_41) v2_77) v2_1271) v2_1687) v2_2161) t (sub t ht)
private theorem v3_11 : covers 3 ts3_11 := by
  intro t ht
  exact ⟨11,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok3_11 t ht⟩
private theorem v3_41 : covers 3 ts3_41 := by
  intro t ht
  exact ⟨41,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok3_41 t ht⟩
private theorem v3_1271 : covers 3 ts3_1271 := by
  intro t ht
  exact ⟨1271,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok3_1271 t ht⟩
private theorem v3_1687 : covers 3 ts3_1687 := by
  intro t ht
  exact ⟨1687,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok3_1687 t ht⟩
private theorem all3 : covers 3 (LucasFinite.targets 3) := by
  have sub : ∀ t ∈ LucasFinite.targets 3, t ∈ (ts3_11 ++ ts3_41 ++ ts3_1271 ++ ts3_1687) := by decide +kernel
  intro t ht
  exact (cat (cat (cat v3_11 v3_41) v3_1271) v3_1687) t (sub t ht)
private theorem v4_11 : covers 4 ts4_11 := by
  intro t ht
  exact ⟨11,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_11 t ht⟩
private theorem v4_41 : covers 4 ts4_41 := by
  intro t ht
  exact ⟨41,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_41 t ht⟩
private theorem v4_77 : covers 4 ts4_77 := by
  intro t ht
  exact ⟨77,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_77 t ht⟩
private theorem v4_451 : covers 4 ts4_451 := by
  intro t ht
  exact ⟨451,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_451 t ht⟩
private theorem v4_1271 : covers 4 ts4_1271 := by
  intro t ht
  exact ⟨1271,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_1271 t ht⟩
private theorem v4_7471 : covers 4 ts4_7471 := by
  intro t ht
  exact ⟨7471,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_7471 t ht⟩
private theorem v4_8897 : covers 4 ts4_8897 := by
  intro t ht
  exact ⟨8897,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_8897 t ht⟩
private theorem v4_9881 : covers 4 ts4_9881 := by
  intro t ht
  exact ⟨9881,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_9881 t ht⟩
private theorem v4_13981 : covers 4 ts4_13981 := by
  intro t ht
  exact ⟨13981,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_13981 t ht⟩
private theorem v4_15127 : covers 4 ts4_15127 := by
  intro t ht
  exact ⟨15127,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_15127 t ht⟩
private theorem v4_18557 : covers 4 ts4_18557 := by
  intro t ht
  exact ⟨18557,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_18557 t ht⟩
private theorem v4_23771 : covers 4 ts4_23771 := by
  intro t ht
  exact ⟨23771,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_23771 t ht⟩
private theorem v4_52297 : covers 4 ts4_52297 := by
  intro t ht
  exact ⟨52297,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok4_52297 t ht⟩
private theorem all4 : covers 4 (LucasFinite.targets 4) := by
  have sub : ∀ t ∈ LucasFinite.targets 4, t ∈ (ts4_11 ++ ts4_41 ++ ts4_77 ++ ts4_451 ++ ts4_1271 ++ ts4_7471 ++ ts4_8897 ++ ts4_9881 ++ ts4_13981 ++ ts4_15127 ++ ts4_18557 ++ ts4_23771 ++ ts4_52297) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat v4_11 v4_41) v4_77) v4_451) v4_1271) v4_7471) v4_8897) v4_9881) v4_13981) v4_15127) v4_18557) v4_23771) v4_52297) t (sub t ht)
private theorem v6_77 : covers 6 ts6_77 := by
  intro t ht
  exact ⟨77,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_77 t ht⟩
private theorem v6_451 : covers 6 ts6_451 := by
  intro t ht
  exact ⟨451,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_451 t ht⟩
private theorem v6_1271 : covers 6 ts6_1271 := by
  intro t ht
  exact ⟨1271,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_1271 t ht⟩
private theorem v6_2387 : covers 6 ts6_2387 := by
  intro t ht
  exact ⟨2387,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_2387 t ht⟩
private theorem v6_7471 : covers 6 ts6_7471 := by
  intro t ht
  exact ⟨7471,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_7471 t ht⟩
private theorem v6_8897 : covers 6 ts6_8897 := by
  intro t ht
  exact ⟨8897,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_8897 t ht⟩
private theorem v6_13981 : covers 6 ts6_13981 := by
  intro t ht
  exact ⟨13981,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_13981 t ht⟩
private theorem v6_15127 : covers 6 ts6_15127 := by
  intro t ht
  exact ⟨15127,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_15127 t ht⟩
private theorem v6_18557 : covers 6 ts6_18557 := by
  intro t ht
  exact ⟨18557,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_18557 t ht⟩
private theorem v6_23771 : covers 6 ts6_23771 := by
  intro t ht
  exact ⟨23771,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_23771 t ht⟩
private theorem v6_52297 : covers 6 ts6_52297 := by
  intro t ht
  exact ⟨52297,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_52297 t ht⟩
private theorem v6_66991 : covers 6 ts6_66991 := by
  intro t ht
  exact ⟨66991,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_66991 t ht⟩
private theorem v6_69167 : covers 6 ts6_69167 := by
  intro t ht
  exact ⟨69167,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok6_69167 t ht⟩
private theorem all6 : covers 6 (LucasFinite.targets 6) := by
  have sub : ∀ t ∈ LucasFinite.targets 6, t ∈ (ts6_77 ++ ts6_451 ++ ts6_1271 ++ ts6_2387 ++ ts6_7471 ++ ts6_8897 ++ ts6_13981 ++ ts6_15127 ++ ts6_18557 ++ ts6_23771 ++ ts6_52297 ++ ts6_66991 ++ ts6_69167) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat (cat v6_77 v6_451) v6_1271) v6_2387) v6_7471) v6_8897) v6_13981) v6_15127) v6_18557) v6_23771) v6_52297) v6_66991) v6_69167) t (sub t ht)
private theorem v8_23771 : covers 8 ts8_23771 := by
  intro t ht
  exact ⟨23771,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_23771 t ht⟩
private theorem v8_69167 : covers 8 ts8_69167 := by
  intro t ht
  exact ⟨69167,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_69167 t ht⟩
private theorem v8_82181 : covers 8 ts8_82181 := by
  intro t ht
  exact ⟨82181,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_82181 t ht⟩
private theorem v8_97867 : covers 8 ts8_97867 := by
  intro t ht
  exact ⟨97867,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_97867 t ht⟩
private theorem v8_108691 : covers 8 ts8_108691 := by
  intro t ht
  exact ⟨108691,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_108691 t ht⟩
private theorem v8_166397 : covers 8 ts8_166397 := by
  intro t ht
  exact ⟨166397,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_166397 t ht⟩
private theorem v8_306311 : covers 8 ts8_306311 := by
  intro t ht
  exact ⟨306311,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_306311 t ht⟩
private theorem v8_468937 : covers 8 ts8_468937 := by
  intro t ht
  exact ⟨468937,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok8_468937 t ht⟩
private theorem all8 : covers 8 (LucasFinite.targets 8) := by
  have sub : ∀ t ∈ LucasFinite.targets 8, t ∈ (ts8_23771 ++ ts8_69167 ++ ts8_82181 ++ ts8_97867 ++ ts8_108691 ++ ts8_166397 ++ ts8_306311 ++ ts8_468937) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat (cat v8_23771 v8_69167) v8_82181) v8_97867) v8_108691) v8_166397) v8_306311) v8_468937) t (sub t ht)
private theorem v9_11 : covers 9 ts9_11 := by
  intro t ht
  exact ⟨11,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_11 t ht⟩
private theorem v9_41 : covers 9 ts9_41 := by
  intro t ht
  exact ⟨41,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_41 t ht⟩
private theorem v9_451 : covers 9 ts9_451 := by
  intro t ht
  exact ⟨451,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_451 t ht⟩
private theorem v9_7471 : covers 9 ts9_7471 := by
  intro t ht
  exact ⟨7471,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_7471 t ht⟩
private theorem v9_9881 : covers 9 ts9_9881 := by
  intro t ht
  exact ⟨9881,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_9881 t ht⟩
private theorem v9_15127 : covers 9 ts9_15127 := by
  intro t ht
  exact ⟨15127,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_15127 t ht⟩
private theorem v9_52297 : covers 9 ts9_52297 := by
  intro t ht
  exact ⟨52297,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok9_52297 t ht⟩
private theorem all9 : covers 9 (LucasFinite.targets 9) := by
  have sub : ∀ t ∈ LucasFinite.targets 9, t ∈ (ts9_11 ++ ts9_41 ++ ts9_451 ++ ts9_7471 ++ ts9_9881 ++ ts9_15127 ++ ts9_52297) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat v9_11 v9_41) v9_451) v9_7471) v9_9881) v9_15127) v9_52297) t (sub t ht)
private theorem v12_97867 : covers 12 ts12_97867 := by
  intro t ht
  exact ⟨97867,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_97867 t ht⟩
private theorem v12_108691 : covers 12 ts12_108691 := by
  intro t ht
  exact ⟨108691,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_108691 t ht⟩
private theorem v12_166397 : covers 12 ts12_166397 := by
  intro t ht
  exact ⟨166397,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_166397 t ht⟩
private theorem v12_306311 : covers 12 ts12_306311 := by
  intro t ht
  exact ⟨306311,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_306311 t ht⟩
private theorem v12_468937 : covers 12 ts12_468937 := by
  intro t ht
  exact ⟨468937,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_468937 t ht⟩
private theorem v12_520801 : covers 12 ts12_520801 := by
  intro t ht
  exact ⟨520801,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_520801 t ht⟩
private theorem v12_575267 : covers 12 ts12_575267 := by
  intro t ht
  exact ⟨575267,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_575267 t ht⟩
private theorem v12_736901 : covers 12 ts12_736901 := by
  intro t ht
  exact ⟨736901,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_736901 t ht⟩
private theorem v12_760837 : covers 12 ts12_760837 := by
  intro t ht
  exact ⟨760837,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok12_760837 t ht⟩
private theorem all12 : covers 12 (LucasFinite.targets 12) := by
  have sub : ∀ t ∈ LucasFinite.targets 12, t ∈ (ts12_97867 ++ ts12_108691 ++ ts12_166397 ++ ts12_306311 ++ ts12_468937 ++ ts12_520801 ++ ts12_575267 ++ ts12_736901 ++ ts12_760837) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat (cat (cat v12_97867 v12_108691) v12_166397) v12_306311) v12_468937) v12_520801) v12_575267) v12_736901) v12_760837) t (sub t ht)
private theorem v18_82181 : covers 18 ts18_82181 := by
  intro t ht
  exact ⟨82181,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_82181 t ht⟩
private theorem v18_108691 : covers 18 ts18_108691 := by
  intro t ht
  exact ⟨108691,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_108691 t ht⟩
private theorem v18_166397 : covers 18 ts18_166397 := by
  intro t ht
  exact ⟨166397,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_166397 t ht⟩
private theorem v18_306311 : covers 18 ts18_306311 := by
  intro t ht
  exact ⟨306311,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_306311 t ht⟩
private theorem v18_468937 : covers 18 ts18_468937 := by
  intro t ht
  exact ⟨468937,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_468937 t ht⟩
private theorem v18_520801 : covers 18 ts18_520801 := by
  intro t ht
  exact ⟨520801,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_520801 t ht⟩
private theorem v18_575267 : covers 18 ts18_575267 := by
  intro t ht
  exact ⟨575267,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_575267 t ht⟩
private theorem v18_620207 : covers 18 ts18_620207 := by
  intro t ht
  exact ⟨620207,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok18_620207 t ht⟩
private theorem all18 : covers 18 (LucasFinite.targets 18) := by
  have sub : ∀ t ∈ LucasFinite.targets 18, t ∈ (ts18_82181 ++ ts18_108691 ++ ts18_166397 ++ ts18_306311 ++ ts18_468937 ++ ts18_520801 ++ ts18_575267 ++ ts18_620207) := by decide +kernel
  intro t ht
  exact (cat (cat (cat (cat (cat (cat (cat v18_82181 v18_108691) v18_166397) v18_306311) v18_468937) v18_520801) v18_575267) v18_620207) t (sub t ht)
private theorem v24_3369421 : covers 24 ts24_3369421 := by
  intro t ht
  exact ⟨3369421,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok24_3369421 t ht⟩
private theorem v24_3645607 : covers 24 ts24_3645607 := by
  intro t ht
  exact ⟨3645607,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok24_3645607 t ht⟩
private theorem v24_5158307 : covers 24 ts24_5158307 := by
  intro t ht
  exact ⟨5158307,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok24_5158307 t ht⟩
private theorem v24_6822277 : covers 24 ts24_6822277 := by
  intro t ht
  exact ⟨6822277,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok24_6822277 t ht⟩
private theorem all24 : covers 24 (LucasFinite.targets 24) := by
  have sub : ∀ t ∈ LucasFinite.targets 24, t ∈ (ts24_3369421 ++ ts24_3645607 ++ ts24_5158307 ++ ts24_6822277) := by decide +kernel
  intro t ht
  exact (cat (cat (cat v24_3369421 v24_3645607) v24_5158307) v24_6822277) t (sub t ht)
private theorem v36_3645607 : covers 36 ts36_3645607 := by
  intro t ht
  exact ⟨3645607,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok36_3645607 t ht⟩
private theorem v36_21352841 : covers 36 ts36_21352841 := by
  intro t ht
  exact ⟨21352841,by decide,by decide,by simpa [LucasMaskCalc.table] using List.all_eq_true.mp ok36_21352841 t ht⟩
private theorem all36 : covers 36 (LucasFinite.targets 36) := by
  have sub : ∀ t ∈ LucasFinite.targets 36, t ∈ (ts36_3645607 ++ ts36_21352841) := by decide +kernel
  intro t ht
  exact (cat v36_3645607 v36_21352841) t (sub t ht)
theorem witnessed_small (g t : ℕ) (hg : g ≠ 72) (ht : t ∈ LucasFinite.targets g) : g ∈ LucasMask.goals ∧ ∃ m : ℕ, 0 < m ∧ m ∣ 458723083203 ∧ (LucasMaskCalc.table m g).testBit (t%m)=false := by
  by_cases h1 : g=1
  · subst g; exact ⟨by decide, all1 t ht⟩
  by_cases h2 : g=2
  · subst g; exact ⟨by decide, all2 t ht⟩
  by_cases h3 : g=3
  · subst g; exact ⟨by decide, all3 t ht⟩
  by_cases h4 : g=4
  · subst g; exact ⟨by decide, all4 t ht⟩
  by_cases h6 : g=6
  · subst g; exact ⟨by decide, all6 t ht⟩
  by_cases h8 : g=8
  · subst g; exact ⟨by decide, all8 t ht⟩
  by_cases h9 : g=9
  · subst g; exact ⟨by decide, all9 t ht⟩
  by_cases h12 : g=12
  · subst g; exact ⟨by decide, all12 t ht⟩
  by_cases h18 : g=18
  · subst g; exact ⟨by decide, all18 t ht⟩
  by_cases h24 : g=24
  · subst g; exact ⟨by decide, all24 t ht⟩
  by_cases h36 : g=36
  · subst g; exact ⟨by decide, all36 t ht⟩
  simp [LucasFinite.targets,h1,h2,h3,h4,h6,h8,h9,h12,h18,h24,h36,hg] at ht
end LucasMaskRows

namespace PatternSound
open LucasSparse LucasDigitBridge

def q : ℕ := 458723083203
instance : NeZero q := ⟨by decide⟩

def powers : List ℕ := LucasBalanced.naturalPowers q
def visit (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], a => f (a%q)
  | d :: ds, a => powers.all fun p => visit f ds (a+9*(d-1)*p)

private theorem pmem (j : ℕ) : 10^(j%30)%q ∈ powers :=
  List.mem_map.mpr ⟨j%30,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩

theorem accepts {f : ℕ → Bool} (ps : List (ℕ×ℕ)) (a : ℕ)
    (h : visit f (ps.map Prod.fst) a = true) :
    f ((a+(amount q ps).val)%q) = true := by
  induction ps generalizing a with
  | nil => simpa [amount,visit] using h
  | cons p xs ih =>
    let b := 10^(p.2%30)%q
    let w := 9*(p.1-1)*b
    have hw : amount q (p::xs) = (w:ZMod q)+amount q xs := by
      dsimp [w,b]
      push_cast
      simp only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,amount,List.map_cons,List.sum_cons,foldedContribution]
      ring
    have sub := ih (a+w) (List.all_eq_true.mp h _ (pmem p.2))
    rw [hw,ZMod.val_add,ZMod.val_natCast,Nat.mod_add_mod,Nat.add_mod_mod,← Nat.add_assoc]
    exact sub

theorem excludes (target j : ℕ) (color : ℕ → Bool) (l r : List (ℕ×ℕ))
    (hl : powers.all (fun p => visit (fun z => !color ((target+2*q-p-z)%q)) (l.map Prod.fst) 0) = true)
    (hr : visit color (r.map Prod.fst) 0 = true)
    (ht : (target:ZMod q) = (10:ZMod q)^(j%30) + amount q (l++r)) : False := by
  let b := 10^(j%30)%q
  let u := (amount q l).val
  let v := (amount q r).val
  have qp : 0 < q := by decide
  have hb : b < q := Nat.mod_lt _ qp
  have hu : u < q := ZMod.val_lt _
  have hv : v < q := ZMod.val_lt _
  have hsum : amount q (l++r) = amount q l + amount q r := by simp [amount,mul_add]
  have hc : (((target+2*q-b-u)%q:ℕ):ZMod q) = (v:ZMod q) := by
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega : u ≤ target+2*q-b),Nat.cast_sub (by omega : b ≤ target+2*q)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,mul_zero,add_zero]
    dsimp [b,u,v]
    simp only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [ht,hsum]
    ring
  have heq : (target+2*q-b-u)%q=v := by
    have h := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast,Nat.mod_mod,Nat.mod_eq_of_lt hv] using h
  have hleft := accepts l 0 (List.all_eq_true.mp hl b (pmem j))
  have hright := accepts r 0 hr
  change (!color ((target+2*q-b-((0+u)%q))%q))=true at hleft
  change color ((0+v)%q)=true at hright
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hu,heq] at hleft
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hv] at hright
  simp [hright] at hleft
end PatternSound

namespace PatternRow0Word0

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x18310b0a1511b210049c1a51860ba06450c34190d4002a4800a054008c33f10125855473862810618c914544e2011e2846fa81059a272518b405189932115336c01086c442a4022831d418529b38078bf90516902038b1803981110da022312488c0082b0e5471807122113cc3800025095032e3e1f8585018023809fd05a12234f9440459f1f180144480a3a80b020d216a1188804000106c8518d51b07848816ee14054046c08e42804b2806a4c03553a50102026434c09270c44803308890601041c8282808426639802700a847224bc8c0acce50a4a0a517407081085f43b0ca881492304868310d008c40a024c02722a02f4c10326be08128000c04e1c8e03e814c67348082ac734f0e202d104978200051006ec54592a280721a1001e5d2128f9125154248ce8e0aa8f2f6002c31c353e58803288a840006da0824a99a745d07157a7fa08c50b379cc28027cc35101020906570d4094ec3a9a5e462159750022052444b2033852a17010085915a0708400784c37246844b8467c9256017753471321d60006081214e02ca1029040ded922c4820185919ac4398691c7840b033121c81ac82320c23cd3e8b0403d720ab4021838948d1384418093c32662c82a1c2469cf035522464365c6a45c1c06ca5000012e6bc032d22d462f7d7e309585304d0602783182438848d733167022628060922152064d4b613a900049f018f09667929a60360089008b5b08aada0aba2019427b8c86171212910ad3c6120040e380e021ad8052d3c45e206386828fdb9824a04c980cd005fb8815061bc4242060b4a05419c214088b490b90418040091ace00217c686231810055f20a000048021391e67102c52f012a5041168bd0018e12315a17123444401a0ccb110b09675b621c0028434e147590a7d147a30e391100b00110890c005082a04a10211cdd928512619050ec6aa0501a2890936c23c24a0b998db7a10aea4a8abc26c01493cd5b816660f1c981256a90726c9128000d5b5419b0adb2e06d4084c01861591e061012b8d11c0a42021029052816c02c09260332684904b6d3804c23340d4a938844a994e0ee020281a0f3040083c153a84000498900822041c8514178d521216b4443f0189404a984549289b00f64a6813701ae0703919722a212ac3a2b8c209851a99b4105ce6bac3928688401910d111000505348c0a41d3268a238c884e1a14604408c0703c024f6a104c1822a019222c9f87381622932e0f030c63036cafa40746a082e0d2d3d1284fc744186c19d2117384328700ba81b54602a9c3bdbe286bd5c08524aa8312a81021282794e40dc34a465406436b04690012b9a429d82ea11286d05c13b800983280e748a51c8394362816b9a1480326216fc0a0650a1a79029136c53b0a0015b68e7908712cac0202a1f0a802c3ca9c8a39ca8050483214085e894eab1052294009035e044500a46da801850802150b1870684c5c9076210b188888305275045148c106818b4a4040aac0a0d2980a17f22ad1822d0eb4a14150464b327234b037298197a49980d2d83c4568e031c507a866f4000435040001a9c59d6a482b0e213006005546a0e6d509a2a30e19c04302131bd13297810dc8661504804540280f370d22626939ae00136e71d690c1260284443482e0ca17124130a6a6d4534815300c26131304625516ae5481820b0300e0b414a40c40c84a1168f24b4380088461c0fe3a04a4a084381811f0972533329f1f08405701214c0010480f2089825841e42314c2f2007210181822438942eaac824c476bb8a51f84c6e649a3404401561e402c43c891082401818289b852f5e40c0341404e880525aec4666004796160028a06c0523322edc1846e030a14011145c08ba813000c2ee1403e9380069ccd10030ac55190791e01dca6994a4605221f4010224a90bd9100180da00f059f0a6c0b8688d5852b0848001043b26e32954f508180488582564ca1065a11251834021150022271203610421c14ae5cb212004aa40a1e21d624c066e89df02020ed6504d690213851b1d0264b4b3885a584126ba50422689691bfd30801d803d5aba18594c37240910040d5ca57000a38088680094fea5629aa03b47c4544848c28461006184c8960c02b9240cd84450804de05204018070203b01601a8082142018466411b011630095e8be9c05838820d21e4100c1405c4d11956190121880245153e21c124c030ee8108330848bf9102606ad40550030438449a603375440c580a18a6609a5380c005108e1a4a7340522401a9901b3a25827048500414aacc14c00c08f5883309702e0288099855250c3450390c858a45005400704b429644b2b316404053220282d436a01201328c24e8aa002004021d114f0901931420ab2:Nat).testBit (a%13679) != (0x166864d10c96b01803900fdf0a7024824cc818090340124b80205dbc00a01362eb11cb3402a163180112b430420404a448c0c0e0d1a85109ad040164c107d915004e00c8a6807053791502132c1b00d497d6a499825c09620020b6654a01c8005704004800704d84a414209658082045095021e0980186e424aa990484402c149f090704951b2501029c4958c1060d810c2038600e36829828a700a64704118271872b304a3014186400740c1ee2288132051044206791853201a425902515030520c2a0d3600672398007013bc938409070c5e891e109c4059a9a0029a2020e06c893278126ca8980a9a030237132ab16448ea7aaa8d181356028203a2c3162a53a20908a8050900518903b0c7f16410892000423a3468eacfd0880292826a8243882aa809716606204822c067029026c1041f91b80398643e39c92b1780198448782860200258113c0c400ac090918b2ae8ca1ca45887142c0642c5d25882955504008884220aa1043e09c4a003292148090802303800315b0145954345338037142a85974ad0a0d260a6082c19e9a111903634c440790219880a91d0061014101f9e77530203198085c1c014317e60000e480dc880ac6e22420a0c004204031d7a1110028c946b5c322e13218a0a8468c854305e860110041a280082184c849012a084dc204a400348202b8b5c6039130094001a25410054846e9848490612a9150f1431e0cb373024c081901158f02847800584073304744033a962c0e076282b4031b16820eaeca49001021e058c155e6b19200c0d4718cb52430c808c9594411532eba0b8d58b80906b8e770245841018be533820510eb002bc425a01541f1ca0822400489c83202001680898a1420d104988b035226e320e11293a459312008c18923920800d4315d0180140999608aac2d202c954ad0a1420801119a0061900913299044584236081a180391058b11a20c003440cb004108ad852948d2881520418584481e0fa07023a860003412a42ad1320273840e0008900c2002865a1e28c00002824590a0803111cf104018aa5a16f00920814ae000301550910620031b00d02671143d545f35055880003723981754b0005c2fe108079271a290692478305040259d4809542b76260bb08b6a842d3802caba00341aa169908200f700c269212921c54383118d364a0140c68009486c8200048052a10b2c09448f1056cc1c71c1518124e8810a50496a74041849586bf9072c4ae062c1191b200648f90013104409072860219a3c1504955420873c64de0140094190a9cae9d38e485d22c8001b931a801960020080680080a786cec6468202202a706401912c0e89e181014846854aeca405523e86c820884848078282152da443c3a012518a8c0037000460443402871224a085608d0eb98031241002148403e0b9e41309844805745a9c306909399005c2e9004d564ac8b430c500e683c02265d5909200049ec884e02022654102054556060650438154508164174b82284b4011c2cc110f0859101091c24451d1d0c000eaa489e3982040299110814269203488191900324f046002125601c4c700c400910c4e7404029929c4032438a7ec0458dd0b47040061421ca334b0200a3202049e23406e260c5000808411c5d00a810252d60a485188084430484822824411444416184b80b62a3092145482386806c903b50499a1441a80998869a95a342e056000c4ac418062008aac51a12c1030252322003001982c28358c201210c87413640142a1215013704b6221d22d9b8800e3004854510670150419a8088626382603081a1086078bb920536a4082f95aa85c14ca306488e809a1211e8d801443a0cc00d001a070045182823521b4965cb18551e0d74d920488420c5988844854db0a12ccc8609d09e8b06203100214d49008cf0020241d040781540910bc44a041d73142e04433040789c00b143046c3e450508050055a7809a0a080e2400bd31589162a2c280e42447857805b4052100a998106b05c83a434092c06501c962528922102165121282480d22405281415c00cb20c71011e8d0c128042e40a2a5100263074f00969013e138e39560a38090ac0c80a082185c22d13b98c67208a245a45354e457ac53600112101000c38a5c64809cc20373339618b0870701d65902e22c85c3d73219008999c145e23989160ba13b50560ee0c8d414f12080107c0080c0605400418201016c000258cc7870f32045020308e502436b28e2864342a60c1ce2792b0a0881205226011012d24a033491d413875820493a221147087a9c282b526288110c111255ec4880031009a6338bc6019112a00a2400764a092b1a52148610160bba1e0ea834840131480c802ce81503014af201ec248686e9499024484c:Nat).testBit (a%13681)) != (0xdc60a102c4004a5a1c6002181a41b85003705242a200823dea408842aa400050201413c7051f1d15000533107126f209628b84000007615729842825e0032008c500210cca4f001000642e441c18040422029d55e805020ca413600212024028bc124c4c110016151148e41588410a022086013701040042c262428113f00410d41447459418194a1cc8258937aa2e3c2458859cc807100050311e6899111b345d290009444400158902a28e44400615002c251c58746404120a565e040200531ca3b9022b02660228750e38305000203884f0866f5d844c004c19864d08da8820c788bf11c3a0ec268aa10e2f6d02e258069042d1943059d22502bc904c059283ba14929984420080830a1c014008040400189890c8a888122901d18927409a2266320240018b89400c054190103186062102214009019bb25d4064284c13438a36072b86c0536580e042a84a9b902988a5ea52a05158102012016001c4b6c30171280412848606c447028e82020c0480080913000b0030d01010c4889408ae22b680416988033c44306468990044515680001922318232025c88683668342d4c02198128342874d2329d6052a840100062000350f7548705ad0826010108104aa0a49254a801801c0eb94f82100a42a28908458010203e318582a6050dcaae5249e2632050b19881fd21a50064db1f0f2c864485c2a0e0812e0e11b964a1c08015200c65c0180e40420808a040723052600104013428c5452bd6183c6730032636a03215da24036543a80805d203b1be206e1094940408804c202a92202e31009a931289c0101021881463954302da4a056804544006a10a1e9b248034ce93ac01008081007d22648005258b703ad01008898658000022c008502d41092418c440048c0895d0c2e00513bbe208150a25c0001a80d1210f810c814f29341c12a8280c14c0a5822426855f081caa339aa04f02512e6084c44003b0ae39284528714043a2c3c8a4738f106e1107608c81380be881e082ac4ab1cc047224f508b080066f80d431025cf03e0a401c272488018035395800a8d5e54b08511060ac3851277202015a219b312890a769e202600d05c11c4085c43490c33b215422880e9e12404b00b89804a716295a8a56b0062038062428cab4c69506805e18d2c346ba0083bf480212128832811bc120143c8941a567dce8b838340c02191005852588078d8038d88b8c5010c4c2444428c235b4338e130130a400e70b806c00da28aca40101014c815603378c20055480b092f0131001109060ad179a052220c52035d424c300903e630a688c200106809031589188200292e01000b3006781809714212d7a02101705504e53a2126d450e0040260198548122a91347094c203601622644514077060c00a06fb060024096485601144f38a463a69417c48114800996103878c02d93a650a828443c981041658188ac66b41f7024210cb8028c3942e0024a1020b561120302846854311134044de80000584009858e282104b848070848e040480076b40d2847241d24017a0d3940a631981290ec41e2874205b218005018c4a05202a72c20e0e018b44064001e2b4700c00016c842e04584810802ca26a097001e80c2c31121242701108dc00414087520390a117a270030326b8881c5808940020940c2d4b3dc2588090182a0c9e144910605ad2444820410e30c78834310080f00c04b820485048206406014180416050b10606018090a19d5184c18c1dda09a1a61223400b842843943e4d32148aa4623b2c7837841b040326087a3569b0019200734588832512182d854a9e586a85521248313288b4622209272c4a040202bd80d06281c31c072b30ac61604c0c0214910ceccd45da0668d4c09a008021812219408803ea190d9d4090f8239808201a64fa410f00d320d48a48d148741b507be009049304015604a103da08020990283a10e0092d7895b0207d204286094600343d8d58c1a15402012041a50c4402208319504600e121a1d1300e0c0d491ec2000259005044e09b01403020270b014213880304286587162508008422b53064d148201c125990030189234450c040938d406801a0091c58e050131a6abd45408485026d0e400d010480f056e60544a590ab041101e548c015022c4048204848b82104050065207cd81c4286000f4d2c198444952f01f47080868910488a241a427052d13c8385251004044080c845100840f224207510100020bc4fb00519a10a46604a1efe2028c0fc80017e834822478d8f04a06e8a358a4123022290249288d1a218200883006ba114189413480d0116052e4a5e881005df400d33831e10000658b8a70a61820a6e0801a6644551644f6098012540323824610b08c0d45115eb183c400c2241:Nat).testBit (a%13687)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [3, 3] (9*(2-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word0


namespace PatternRow0Word1

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x90008000000000280a50000106101000281401804040c10842c014040104403440a00602040000040cc40802040c00000b100020400441004010100090c10100090000050100080824004008000002e00023c01000102004000a8c2284c7540d0802140200208000200c02030008642000618003204040210200040000605208020808360a000e000824000062c0000052040204000880c02002145a00c4c10840086000403400800544110210834e484c109010004000424a00042080402001020840050042008941200930a002003034008482001100100620071103280210000018e00081000002253128040160a140000000024040200b00020040050168000c4000a22000080018041030008000001800044a3cd02e80280010c00a1001c400000262248000a3008c12072805005443102010000000088000225000d0431000001104440200200500400410c001048044380a2001007150820000c11800d0600000000004138000360010a040002024c00c4080030000008021403810000000061020102e2061006010407204192266000100044a0000002800000c01088010c440000000500120400a0218000000001000000ca024053000001001080205108304109200000c00161400a88000005002224000c1c024100010000500a1803045000803901260040008000408409581888a000204202800081005000000781040c000a0100409280001802980609100894a12880a680c0003004b06b0000782a006001040402480040201280440ce01000005200e09005c8002000030110c0000000024011088700a802022920800202184020020800f08400004610054089001021008080a09026c4911010c0228010008144050401220410cc0020821050620808800810004063010000001000041000c0031080001a0000461083802d001000610090025080960409d004095440018240200202a3290208e6402401000800090010200006002086000000a000004a005801058e900004040000400144004400004200008400000050000800824206440a0028008140540888005250009500084000800800006020a080000400000088098445401000084000c930010a0860035004002022043040008040082280900006060008008008e210420800840088000050000000588908000040004064168842000120000044042053000000180810401c02488390300431005501d800400004080141a00418088800410281260402200080000664968200110:Nat).testBit (a%7283) != (0x10484220280820000081401d0144d0405181040042000300201012000800000000010820182000043040330080010004004808041001533000040000800012400e00002404400521082120d1108008000810003800400012008800400000408808a0102c00204908088000202100181023320800010a023c1010000101e6300040010080802002080086000000e2000e10419003880048000330020005018404020080530030001000a0080202050140180c002081a00840000014000130862c00082322000082ae0020000c0001800502484002a0620a080008a40410291852000204010110000139210802000028006048c604130402008040041002880a0001061800880006008200520498009e8090180880504448000060c06089182221c11000020a10a20001238008642044000880008440808200000002000002002000d00409288a13018800000845248950008020000010000100280011c4202000401040000082804600842401000842800020101000084201080009014400050001401c020086000040000000062c20001200000104832212700460218ac0022008120020008010000400034000480b0a2102008c009808c20440800000100000850102008ac41900008001044273600020800288800000040a00008032010004280010300402000500093900420004002000042001105804a020001000200a12007c42200c47021102b080040080138180024000c88800100800020001880005710004a02b106000800440402e0060c6008201100214000002206040083084804004800a00402018c00008a0006000008402422a021202001000401820400eab1280000000822421202000004030620803410240000008800200b510200c50380900000a090240a044420808008080f0024400480a00002030081240881000009814a641020009400004002020030205010109690d0c62313420e03000400826080010028000a60401c0000140201a0000800080409140004082002001044000402d0121002020342a80a0010c0500841020800018a90e42600c8225276400884e0000400408c01030260010001010000201018008860040c002802000002280012000b5000004a01090000008920a04404000008a05804a044009007004008800022000002020146044000008102046128110004400050000048e3080c02500202000f000c0004313004268608a502830109080100080010025000801022380c20505205200802006003002088401000:Nat).testBit (a%7297)) != (0x464902414000000a8030900000000021110004207201860400840dc000000c00020c0049a080004d0000a400214000812240100402200008000601801028020004000581300000200012400140100222002a00a1210301805050048080480000020140e00261482000020003002061080000001600020020008000c10248001004002500400005008048f039000220040c000220860805588800221410410000a000000490500140040023000004210600b00090a0808002020000800882200064408018000100000088030100124066040c1410000280000800088010040204f02001001e04100000800000030040000480002080180014000082541000469c80600800800044022200398001b8804010800014084000200820c004400040a1908040003db0010400140230810020020a0010038c200614102804000810004000020402000b4140002a028000881900a00410000448080024020010508012b008000000001060189010088182011010408000008022100000011c8000100000041280040110c00a08120010411008081000004a880050040002000080000310b248000c004800620000141440a00001000000200004100030101080008301004300600044022009000320a0302000120128020440308000018004a000100100002981c0000c501801001400560000210e800480308510000901040001214040080141212080200200400004004400085010204248040001000042c0040080140410281080020010250a214bb0048028008630240000198010000030a0042002024040c09154005134f00480000080080800300000411028500800081920000a40500010000940044004214004008002561004228172420000c0008a043051108c00a800a1440068028000020000e1010003220610080488202018000000000000004400204080014100004c40010324280042902084081050261008081018000080001a8018044300000301114884001210c39002b00501bc01120403050a10a50400200080622010020400a200a0000a0200a02001201600284108e0e00a0080c0024600240000a00d00820021840810880044a100080e0220910404040111000a01800008001845188018c0018881080220412903b08001000010010210008800106080512140072300800000496000a008a01452a0080000400340200290051304c80a18004300900a00010446400000820c0040004088100201085220200090c088480008800901900000000800201:Nat).testBit (a%7307)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [9] (9*(2-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word1


namespace PatternRow0Word2

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x886000004002041188800002101800010143400c84080010f9800000122092092000c80c06142000000020001041000000002280d1500080400b204000221404ae0804300040900093200201110240018014000001a0803000ac0080105028048048100000203001060000410da030808008050281040888061261c282a0188108000a8090000005180000060238488028072600100210800800089124011608088b804020085008080040a1c83344a60488000064204004a840402010420000090a010025100d24e204501a11000200f0000a188010828a2040c401008923010081080005040840000628800dc80c4004080531044020000c001526020080111006909320088280188301298961004ba280010066884000231400250082901081800020a1091008280b002010040210043801016180010000900c2000010040430001283182001000024440413622112010c101209000421458282851000915e2000130c28001242100f800480088604681608181884001004081020820000102285c021a000201108004290401001086400004003203082100400006500000804010005a805011020204202400085001820100074002604000088001245080500080815508002040068c50601381400408220000011848040008000040201008090408401b88040481a28808404800403000d4081001000000510002120090c9000080004041008244004002100400000c0001801800400020810010088001182402c0105020c28740490488925008800020020200230054410401010041004018020081704200000000110200152104081000000a04016000096902033844002001410000ce424402020003000800114104854901140202002860620160014202200000005109604020502848422610208088060144c0030a04005d01140800a410500010004002c06c480000100330024400580008400188000e8184010040020c002020820a02c00c10000810161009000401008004b5e524402008c08a000d60008a4488003092202404910080020802686040000800008200232a009028a08409000088008000a1200802208040941402100809001209869040001c0203100800c261c460480041041000084401b48a100820048800800041080004440008040170a004080800021301080408a010b80200284210048000848241000008000200040d40c00008980000440308007020020034028926040008190010811980000080200020088184b0461:Nat).testBit (a%7283) != (0x291430802084184028000e018a04400010840182cc00000040910a80010000c0000080315320084020404060422880001200000000c49304602020082280012040200001442084081080000202800080091218408ece80000a000000120002480140821120405600610140020001b2002028210000202011090740001020000000100ae804810080824190000224003100800401004080320a6cc4080020010400000000400481240487882008008040040008048808010800a504011120440024208008200805008020408401109101c8a08080019210148042400110c0c6911438108105001031088010011484000110000482004020084406004124002126011200c01210042001105048800178821050018058808081044002095050502102000000c1440000000820000114322000204a0120008201000850820201d410208004080503240200040004461046800014a20000044100002000909150100020800000083082c83000000800270000001800080800010201094042820098038802810008000921825000200e020020200401221080001a20620880cd103014848081104004008950000000058a10417c3120805090000000140011400a100833010000000002001024021000000003000000000104010c0204088100801340000a42834064041040a1310107101cc83c0400243000681000400a6120201100700000000600c50020400a00000400001862008000280a1000880200fa09001919100045448480041090004080c000480000800039208114800054000070000c41800000300021000600090802083400400400825740a000106828040400010220080400880822030800c020024005084020128a8948020c03081002414c00870408060030000a02002090e8000818121d4063011040040a60000041005002c29300040180808102000500081401236420c0001001240221c08420004600014000404928820000400808003100008c0400008400140081000009006800014100864a00041e03a000080038284044400150080028028c10880048124460080018aa0b2410120d0072800a000201472d000a010401000200100200241088a000002242420040c480004180800035008881090900081000410000038207200a00804920d304000308040000890800020801254288a59010300800220200000e0040100629220002203828002802000809aa400080890b2a80810004350082028042b1200000040081200504030000000043:Nat).testBit (a%7297)) != (0xc0000020100800012090260a440024008800000081200000d4190018000002092442081409610224086809820060400010400d821400060048c10020200b533106008004300180000000005000c0000088c00824021008000086120100d846d2014401270060b080004001820854180056427908210400028080001020000a00462a2d40008010a008c0108102084c1030834000208419040200412420001430050224200098208002004c204001124002400920014000281010050808000021080208482408042040130000a91000422054b8001000200800008006040001d2010081008240820082c09000800008118a3003114003102820b5500041000a0c2400002020000084405884001040080180004000102852404180006000410500c01585380020220262010800004c00002091018050620410008059080a800000010c010002c000000000002080a601a8082020804240900051010000800002108084000030201000050100820421100090001d2002008ae888010008488401008010101120041104056008008020408008100000202c200801f00060a80000e001301029400060027a06208040c0204084400bc440094280000013201a811944024a1200480842080004000900800808104a1180840004820000001020800402a500000019042020010a000042000b0a000802409000d000404021000302002200008460200c1000b0004022004000003a420002070000d0400c001000b040041000120082106920000002340a102002000028101008c2400053220708210201400488040e01909000009288102a300080200041008062000804401b1400004050200110004100200008802400020014000140010303102804000034140a0203248502000440500a0918208810210548141011410210cd290400000000404900289800238308000e08024800000814000000890034100040000600c0100000040208202300840000800a00054022c8c140000203480410900000044080060001001000220001000400004a0048040038023000000001841100008020082209209500850c0020106004009000000e8050b2020584d8028406002a0103940008e2220120401800000940000d000000a508600153001804400218c001110a001000400090a80000020080000a2800000004000a2a00f0001188010a28d0020209420040490c00d50224013124070841040a00440000801e040010000000200a840000c0804800304000088000e0008140a04:Nat).testBit (a%7307)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [6] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word2


namespace PatternRow0Word3

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x2000206008014600000805084900008002840c20008c8000002004004241052000002080000890c008010100000000101002900008300020056000000a1102020000408000000000000000601000a000002a10000088098160002040100820900000000400104083008820000000104000000000000881804000000000000000001200200004205404800101c8400000200000c013400002200004a020020000089000400000102c1221148000140010000010000800020041200402000008c0000c0440006880000081000004009008402000046200002502008028000800050000010118440080040000122000404210840000040108000000020a01180304040020000a000821002000020010000004002108002004000c0500010000428000001100050800000024080080f00520820400214c000000042900022020420000100080012042000008a040482200030020800400500288001000228950088800008400122020104801000000050020083082400080011000002202044440000100000000002320102400000800010000004000000040200000200000501000000001a4420008400080400a00001008a02000020000112202002004004042b0019000000001000048040000400040030800008041044040020c20610029120800098a002202380200c80410020104300201001001040004c9040288022400820e20014200000040022100000840010000000482005029040800101440000000800008450000000000b02001040001000108620002100000c2040000090000000080000802000108202110100800090c0200006000000000000400002110002100400880008021821418009400020010000001200200c02018080028319800040882400108040001000500004040181100302080000409803000008008013042008080010081002214000800000000180020420490484c12000000000000410004040010008210000000842000040328000140000800000000000010000220a2001000a401008890140800000040020220000c80800288000001860a00080000500408403000124040011008004400100000140400102008300a00004080000409081400070020200a000180340004000000002000204420c020200002180120104080810011800800204008188104200000000200010003002100800000000004000029000230008000300231400d1000010028080100250004402a01401020000000c0100010008804000082080a02280002020218000500000048004035000104000004504a090010010000010086800e10210200810020000840020212201800000a00c002006020008800460000002000020210001400000002811000480080850001400000000001128460000082034000043000862400210432022048040000081040a0000300000803000000020001000002982040404886404184006008000040000024300014008600210000210200502a14100400020000104000400000008000080420802080608004800100808040000004000c0201004000030001042090842805400021020008008010800200020100000300000022480042000124000040204085001000034080004003c0000000080200002040001000400008000880108020100041b0014080000000300030040000401a00500100210000030a0000000184014001201608022000031004100004000200010a020002400903c02400a00000100400a002804000820008000000001000000090048001204010208452200000100404800001008011000522000001090120010281000000100000020000010c40020002829000004001042007003004042000000041000087000020c00120710201004000100043004814010c00002000024406020004000181080060c01800002002802000000010004008000100000000000200000800000000d00000001100000100220401000019100000002600886008000025005000201008080b204081000000080220508008020000000b308000240022000248010418006104000308210018010088010004001001c8406820502008420002020000102024e0020c106801808800030802000006620204808164000005100004032200001600180008040400001412900090410001082008000000000100488202000008000000008120810c090100111008244ad000000009240000080400121041440004040400041400840100000240040014002008808430000000c82000000588900000000120810018020a0010000148040a00000000000100563201040020009130000089809442009020a88432400410122a04005100000b2009908008258004782002300:Nat).testBit (a%13679) != (0x4000000005040002060c2400000083000208081000240000222000600014100840820000010000800800120004080804800000440828009090103002082000300000420240002004014a0000100004020400040201000000003008120100004084010000000000000002000900000010401414100028000004400850c80021048100102001000000000000000081040000200c0a11c000210000000000840051430000410040018848080c4000000040080006010008000000108008302404a0800000000010201012100000000a000850000060080100000308012200200000012400800010400180400000208020400020008803000080a0004020024040100080006a1045200000000000090a100008000011400080001048010002400000002040020000200008800012000406040c0108048440000000038042001040100084100000800200008088802204008000000050400122000001000000000022010004d3000001100c0004424021081020080aa080804002401200a0440800010008004034002110040a040003006000480000010048210088020020002000110100042000000000000809820000100000000004a0100203418081080800000004004203000800000044000000210000000022089001000004010c82000000004028004a10020000002050000000008000008012000400200000c0400808020000005220580000100002204000200000000000840000040004300022000000080440000c00040000120002000301400080402200098000120020000080008802022254014088100010020020900082008098804020002000002000224240080101000002000c100420100a00000000600009008028000c04404410110000000000480200202000080105002401904000003004409000002000001002088140042006024700800020208008002001010080148040800000604003001001100180000000000001040402004200000e000c4480802040100c0010202800200020002602000040a420000608c0008080210448001100004800000484008000210441910800025092011000040c000204002020400300808000404100408008a0000000008804890008810010028000040000040200008112052086800040010000400020020804000000000000018000a04142800110502502061208080598002281244000112c0c0002020000000200004840000009000200010110000120880004041000c020010410100000c02490908008881061000020000000800812000040100008010004080411000040002040080100200024808000480c0000000008000500008118000001004800403010004808084402010005208100901c0180800310000000300080680020285024050e8401c020e10200000000c0000c0080000000080000010082006000480080880408048020240000800106220080100000100340004000000240010040870800004000000040200014424000089820002000800000001200000484804041600180424021000c000010c002040102000000210100400040807000290002040004012008082000804008008221002003e00801001490000002400020010802000310000000012080200000000200001004248100a04282082020010508c00840020405b00000010000002101280000002000200000104c500000010400000000240040003001000801201000000020200080800c0028c010200001000000031110040090000020200040203318000008200001081440008200014000088ca00080a00008084001086040040420a00140202a40002000188100010002010818000800012040000110200024800400810110000800000008008208004600000c7421534000900082048001d808400000000000002000048020200000030091008c00200000000800000302013080d2240802800800044010110080039400024882000040800111004001020000208064000001002000082501002002024503000000000001200002040001000420001c10084020400800000040930c40000010030000001202100004008000000013c0011c011104805000000202308101005020c00900420848100000044000014000001002040502080048800600001e0100400010044001001408002000200084100000081800110000001240101004210000400000100100144110460006400020000408000000200100a044025086140400040311a180000000022006008081000002200040400000001004020001080808021120301000c04804000000000024000405400000020000000080a04011000000182020180000082028882010000402000081608000782030200050004060:Nat).testBit (a%13681)) != (0x100102000c002880000000004040000004000200100004010102000004842001000000000002400000800080010400080c0000000180010000088060001012020100800000800000000000e1000080088000000011080000018000000201004010080800081480002000030013008820001c000020800000100141010200440004800000024400051000002a000010081b004200024000420000020820014820200000008400420104181200000110490010000c031040820800000082000300808440014004c0000000014004001000001600141000000048010080180e0800080050401800261404020100108144200400110001020400040100062800226900130b000200088000150000040080020151004000102050901040009168001080010210000000000406100438000000000044102000801054102000220008002000300000000010000004000080c200014402002548080840000000018c204008004008020000a480004080006000100000100001408008000821a00108004840002004020060000001508012200010006000052800100a0060400000104024000000000080800020084000000100020280c0080000100009801001002040008001010800840060800055011030008000102820011000400000010082048140008080800200000000020011000000010804104000804010210210040050000000000020000000001000408004000803000000040100012401000400104200013100000000000000240020041200042000000100410040120000a628081000821012800200000010140000c8400800200000200440480111589200040011004002184002000010020021000000300088a080c4001000001200410002900000000080000400808208288000000000210800002010001042002a02088180002400082004001600018000420020428500044400004000000000904880044040060c8000000002800000803000100004b00000010005090804010000000010080000404000000000100800100200001000a080001000000000800800002080100030080800800000204000002050120800008004000a1400002029080800000100004800960000010000080000a000111000000000010200009c0000900000080000130000028008000000010600040c0600404000000004004c0c080080010040804040000240000062000042b40400000102848001000301804000020000080c80001002100241410000021800028004000220024000400000008809208180040084004400000004000044540000000000280004000102520000800050080100900002100200480600494008000000084008000288810008605100008100884800005020200002a008002a0008008080000000800e00020018000010b80600042200010200280000801018002000000020200080002080106400a00040100520104010818000000400002420000800000000040000020c1c0000c4100609000101008000240208000000000448000020024000210000000002004014004001004000000001985280200200000004000818084080140008002a00010804000004400080000000c04080000800540022201442c2002808008580080000000804000510600000000300802010241000000004440200000800020002000800151020000000881000400000000480e0002000282002080402200204c442600200400080000002020a8810070104210082000100001101901220070000000101800281000a000080000b008020800090208a0044002084001080000020401612802008204000008000004001c2010a80000000014000050004000022000000020082001840040008405000040000404c200200080000040000042000420258004500040800088000008401041020001000103100000180680000100f020442000019020000040414000010000002000046000100000010004100000802400040880000100044008a0080001220000110040810800800800000000000000000409681000320010020840300040100051080000a0a004000000000082304010210000108002800000002000850c020140042840040004a202000642000802000004000808104080a1920090200040080400040000000c2000002080400012100000004400208c80010210800401040100000000000608004008000000a08400000600010001001002300040000022320000082000000880082c00080000001200061000440000000a080020600002041800403840008000044014000020042002240000002000020000000020400000000c006012a800000c008144140000008002006100110002144000000188018081940c:Nat).testBit (a%13687)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2, 3] 0
def right (p : Nat) := visit color [4] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word3


namespace PatternRow0Word4

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x303308234b209d0830bd72223c09200ad340518d7e2291e3908c8214008250056d8063b1050300440284020b87601a0610464d58a2bd735c189c020aed080f9a495dc523425042c01122f084208010804de948ea2a8e083f1d545374e253167e5918a1118207031a890a2004e4f97c:Nat).testBit (a%887) != (0x825eb142c0a12c700561c0810893e6036a47540400045436808c4043840926380124102a0213902446c12019042da040661064060480100a72322a086445f00208a1d90d108407c801181b196812a4c8401c2527009e100a260e58762c324e40410082810543a12740ce8b02ed26314154:Nat).testBit (a%907)) != (0x2a094280d8c620090e60246c4432103019340b1e8e20908d46d41042b20b80288871be492d502648c84180548848a10468c02b104a9031e42d1560283b2dc8541520100c042910010c5ccd4308911002108920106c144140a4000d14b00d09050069a074044a205c08844449202645a01011:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2] 0
def right (p : Nat) := visit color [9] (9*(4-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word4


namespace PatternRow0Word5

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x9491a081608c1e056495781718d6ab3c4cd4a0a408c4841e42804284568d84493632340380a03d4206015a38ad168c59404909c8a840989002509860740ee87484c10013f2223108895a9330d040015a66a09044:Nat).testBit (a%673) != (0x1c25208222d3e204018114830404c44520d1e048c21318051d09d281290520098e0200a8e08060418080e4080861942200102c0d453c60a444ae044103cc854a889475a100e019051a808601460245a00d1087280a:Nat).testBit (a%677)) != (0xe25200a0922243239215560a02e86921201040cd141510004045c12888763280948ac0808a118d2883207c5900016520a8120462d40514841a0008d0971195024780020081016003444580036540000202c47a304:Nat).testBit (a%683)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [2] 0
def right (p : Nat) := visit color [6] (9*(6-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word5


namespace PatternRow0Word6

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x44a001cbc3820a610a46e0a9447c6d220a50d0c44b2590020a84c4010052821491fa46a84411804c2a0836205162c281344000859a5428021004180e4ed953400e41d0510b014b3049036e0508af1ec0c47c463053611a828099464a1105836081210211110109450811fc08d85001:Nat).testBit (a%887) != (0x326b650297012aa88848181f0822120105002a0740104205c4980b2b2ea1424ccb021668ef6953612005843208ff005511a91244dc4f7386444027997bb5041107c54402213188b3380e816d04caa3472c8680c901a2408435c1142c86913c90000d8009e443bfc1233000c91c1b91d4569:Nat).testBit (a%907)) != (0x3047204e4782b0804a506b0611153800384149001801245800102600250618584584b9d091832f89340a345a8d7261004002204888101efdd0e122acc3e0204761f45a0a841223438039ab121044ca8050a532c005a80004046641099a0409c0f0662f8d020000aa0880208252ed1804a069:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [3] 0
def right (p : Nat) := visit color [8] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word6


namespace PatternRow0Word7

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x1e930100015178e0026c20081a8340f80831260c857bbc12b0ad8c05414210900f0495a70223a02596466462627098d2809e668800401608890f58022a210834cc2c4a063d810d038700198009298001a00327f2c1ba3a2b03c0882e30e4bb018c42eb990047060c24a3a307adf30:Nat).testBit (a%887) != (0x506c058cde40041a2447090e1200156800814d3310c0301001c389254148349ce1d24290104a4d27c40140432c93038b900e3c284ac60808209a0220020005c8aa0360112928281c02d4b06611810018580109c1800004c0ec190d70444b7c4820226f9681d29b21b91423402b8a24cb733:Nat).testBit (a%907)) != (0x6449806004ad0a7d4474c8880ad604002248ca5180600818484210348a551a20a006280a203140542e8011200646821005880d8b603de0e00114400047b3098000100208446300048820100698c1101324741cab75c16c962c101d0a3d2211ea482d3200e218d7620a3500b109213fd30411:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [3] 0
def right (p : Nat) := visit color [6] (9*(4-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word7


namespace PatternRow0Word8

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x400000024910000020404014200040000180100000007050085440040002100402000000001120000000000004030100010600080404000120:Nat).testBit (a%461) != (0x200920a004000021100000000404004000001500000500040000000080001921040012110142005000100248020100400000001002c20090000:Nat).testBit (a%463)) != (0x180010120410000080030000100001000060400000000400000404000040002820a000000020000800000002300006041008100808000300a90:Nat).testBit (a%467)

def left (p : Nat) := visit (fun z => !color ((271881382654 + 2*modulus - p - z)%modulus)) [8] 0
def right (p : Nat) := visit color [] (9*(9-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow0Word8

namespace PatternRow1Word0

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x6e006643e3fb0546512b024c006206e052a88410c2557c164304b2d2164690590c000e7cd844a8201c134a425511e6654a026be404120d95b16118b14081a5082d4a0e1368453c1a4962c12b05d37125a100428b435b008352600700840084007e05015ce5ff502dc0471f37e3585dca45054211bc862758c469110020170202b02b850022d815061a6108c6808f3a280425919000004443e384c5866041b9330cd3892a8e2080cc0664842422008855825c781295d18a98f05d03026052a0013cce6424e2abac0926a688611093b5643f1da5fe52001042d0c4491da31965a8ce6aa54922910650569050d2c117b5930368204424c20577001409083805061f6221180d890048a9a0c04071941d5009c0082a42029dd4a90211100276240e0527acabc08551c9216a5c278530ec470f840081341213708864e13e92421a99a98a47106c835acd1449110218600c8c33f825e81d0bd48275061682801819041e436f803c49190a630431aa9104485088834044248318b84126ae82276369a281e26689280429b140a410a348243112aa1521101c1ae6686f41024200007e1f4200480000022f12c80825090112901084061b642d0417420011da201f1253407105fee4c30f0d2040700c0118ac92eea7623052011b4460d3714b41047a5122707662d8dbab00c880d25706c830844d438c50c140049800b0c70e18200339450733c5002b8401720060007bd408ae92a7050932040050189b14190cdc00653c82d8090984558185a186d27282edb80033c05814c349d822a1a0968801d680ea41f30925b80c082478714c16600b2274302d97588fa094468852100b2b09481164529425a0732262c25803524597d1e05160450a0b49642119812044629e748d1b5e60410a0ad04892408c2102184035a030c5832902600a594e48ce2507fc0a306607baa9140404c2801605094526b3034a78c809e03c51ac012983d00888b3225312406499290c9508214be449c01002e3d0094254828076122234053bba0a3800ba84c0e4c42045400451a011265180204a050261401e91dde728740b0c8890e0120284a0ae69324f868d9a72b8188b151006154100980e504a134818559282e0544b43244296904a8890c0180aefe2e2c0f70ac12086519222680069662aa4c661ab126461f404690b7292bab9880147153417da42ea6c019e900ce7508390043593a250408474f2a66d8904505e76c110dcae7332089020808303b50071086195320040008aee0d123390d045d53818940f640e82341588e146405122884da45104267816518bb98a495ac7203048820456c61210284b2710e11915d2821ca4706a4c1c6021578930a400e0201502048a64007f8746e7490ac5925245659c7464180cf21b030b43c2bec0925c1b07092b44003c6ea09d82ee3ba55487f0dc902046d0a05acf0238308b2f42158401103b80928860320dc8c840ca8c3eb059914825d000dede2000252d89cc0285dccf20812c02228018e485c90abc948538d3010c7140781589a22d16c445b90422c74e6430362c13c81050818a8d067060f067396001213a002a22a2018c384608e40440d854d192d29df81b057110c81207a4f2a63dbb541e0c60329a020b015e8a0182f8969c0031470010148414d60c4c20d88008096a0900b1296b407908ba388da400c483421465208046683500c040e4cf904aacaa72021400630ac417c60c1200992b16da104ac2e142b6091445501311155ae5a8433324223e68175f2aa46485df2a319b5a03b6683b8020164e5b104221254e94880cecd005da0294a0a884488cd5800288391601211c11298d650c009288a7a13864181ee9e52c14848612b05818a42b24086f8a0ba2f40afa1f5602e1a2d80280052041428d58348028b02144303205102198042c204ec980a1b2009085428a4c04cbe810b31281aec5309a89388c9ce2be8acc2810890ac8ed42de5d9412ac310e4f082aa8809bc1101d63600021a00831559e0c2400702b8ed80052043f19c00dadc50ac26b05118049623c22f00052a068008015fadb7d2550a8095428867130502292504cca28680c221008820780620fd0c700d204edb100ca22e0854a2750a40e132430b4685510088d3803802183105033a98a2881bd00822f34085092420184818018012f100c80c841e30830cca820cc985502506e222c311990e60586019a2180140ca00cd860862c9988000c3dc508112823058282dd5d11b94115252031202caf580e5b0f85688050d417db522101044808511e461201080c0d113035093032080c3912c912012530b4804293cfb600043804098638da31d690520d7b641dcc0970203fa3cc04a33414727aa2297c324092e4284c828450ca27ed7351402aa87:Nat).testBit (a%13679) != (0x101409046e0482d0318284007334020a105048c6c87603dc12002221b00b1028eaab022cc870e160670840921400c198287a28d0e68808d24d0504183068cb28046884000c2ac48080a62024036181b0909160b80090b8912c500091c3c2c08940a0164c6a49c1510080940712587b4b394a212445e70d2c848a00b460382bb796130b20bc461dec34208ec882b8e3290c562a288c61711d30316af23d104bc819a22321c4f928131431c94e3045811643484201260ddc8130aa628303d60774df9022c02065e80242089107450434d9810032bd0864032024a7242558a13480225100b30008900d386226281200d83902a0a13426b0860a204810314805629a2201888498004090409120a9ce7ede03120cea08038041945ec6660260a0a02c3c024882b32252134026498700535b41750089bc3de3aae0a5013a53011572223aa0560010090bc924061b039cb01320d094f20598c981906281a021030900acd46c6388014909a04470347cca08b801124a030c1c44681d850405a07449c4221704c6192f323248e7281d54284e46300b2031018225f45082051a746d5082ab501b2dc10b05631f0dc2bc00189a18b6838a01f274d390d0c80476951208de000450d4814c62b5a7e1078aa6149882c00686104052a0020b0532041a601100126500088076320022513300aee236604135f0243821a0510c8c8406452eac258fcf09ad18471569224e4b1060018ac00c10000e5e833013ec02380290094a0a01e032e6a031a09080458490d20d1503581249980c12980085f11a3134392242439696264638e63998624900220ea6100000500c1c844772c58a41d543609093204084626744104a9186c168a90264f792032b23c482160285a13036034432041d35b9d81144be8ae83e83480400446e360885ac44485655b894a433188849261b3a8b4408625c992a68000980840c018293900844131964861c7250687c00c0769dc6b470240160d38b5b05921909c1431324881e19012dd8564417ba88009e00040e060904c4908100b1912c020630508c08a4801282cc801a32108ac10cae292f88a0016c00e76208082a1f9121bd4011402299b0a9940817490cb516842120c41892216081282140a033655bd89608a709c0021461599001821142118511c61c000b44a3a220202a26c098403809201161050a060694061580daab000600a455d72829e8b158c000284a002448500c055695b101976ce42a43870e375c1150288830121590841a84b844d2b481262cd42a9180887c8222904141c8104042d3a0ec415042625301018591810ac466e128008a48016944a582140077e1d48a02c580c6082d20d240bea2c901c9686609a176c5a811200428100064c662d821ad9c08a1f642682002a28805320210fc6104027d0110589212503531848860442d880214744089580683c3a04233117c1f026001448047c7c04850aa8506a8229cf0340040007a2d3a0541900669769405081511a1338d5283716b5c124694330c80724284030d71271c986a491920c4e4088b008d4200201020601270952940114b1623919a25020c50483048a9aa6499166a0b404523102c0664c8d09804a60400170394dd2352b24f0080c9d2108b2dc038318a248a09302480302ec299c6380423901650b8358aa1a065004274c400cce6d7117689c3c4acc20720430013e996bce4082805c0e0044452cd4562aba8eb45092563284545149a430936120b49530328c00602118a8c820d00978ea7a34921030aac053600001367b58313394c20a23151edea701120070204f7a0226d53709192008b7404c082f549081616af000485034a5c62802c48182464220186610010288e026963e2200d80c01a0440a98036f809e453c2183924c20003b60e00cf6f68462554612a8496908451a948453ddf88ca2230c0680206040600234910013880a7a13408318f410109444c01089593252261c7084a20405901e09024f1947a4508c06ba00128d6a81729e1855049f64156c804a6a7c81076630483311822751980400880285866c4495ab46695c00e94100083504868212b24811010001112ac28e524973023170a04bec0a07c084d8525839b0ca094188024846cb1884e412092e263c4ff0971012b064677082e5001228a808010acc48c2a6841b884820062263020001e12a0028000b40350a82440805abc1c4205c16410002626c11b0004460f2405088134a9200ea03e43201a528cc88982264214df8ccc0016c40504dc08830c6245c40a821102004f108c62a222a42224e900a1a493aaa07335c004088362b40c02770b0b44a1100c2d1716ba62284d0464801144017dc0201192203a0daa3380248282884106515c444014228e7102305a1099f869fc6:Nat).testBit (a%13681)) != (0x608d4f8446403b1a0060f93280a63582658756361204228002410d028030c500443801a2030ca09170310d0dc6c12816198281a2a01db8ac10a1518280e1c90f20696a8401a026a900149c1a040192a73e617bc202d2012270389a40040c983bc8c4210e98a484a2802148450eb290a2a600e24071204a3058480254c470c50222b4403c0781a09a912695d7101909a2220c25082988a9249eea80343433074281a00c1018a2201e0ed189c0511104d3d800596cd43e49da338146a231018fa30862000f040606274c31689040c981e56b014004c0444ad402c00098481164003e610b14d44a19a0c068028062f94a9144d709840924338c7cc9704140001e9c091200be13041a1a20088028210250b511528829c0481218222202825d28229129b0ed00a54251dd14a81840c9e0204144a0108a8104840391103006808000226218d434442506eb1c00d81061d082041e717066b200eb031b42402320a8b19000160002101c4800809e6aa9983c468003854c8348040a1a118c017a18268fe1258ec41a808622491830601304428c886006a0d61d8824c1a0150880f0c4260b7c00210852e345210000ac8706227708f0204a61c077e848c049813a7704aa0d9c8b4103142814641c9f3d8341f0a485064d1cec0a0c441011446008e00164a5a60225a80a18140045824a472003059fa4c52b092d03afc13453132ec401081210b000a1a107aa582890040a2931604c1e1d191b098f0000036a200024022b1990aa03380bea4244802a251180104906449e046734193103c19906070254a2654480191eb30ed0a2901ec090087411c0000044ac02c8148a98340044c022b92961a049402ad8162803080d0ac10189215102814100824a3d70a811c42ce48015a590058614102150335c33a29cd700eaa051090909ca472681a00600aa06810102b8184491488e3940445f0c83045a1407fb865400c0100003ca40500b44020982045049aa17a8e7164230c0572a80005a6894e601122c800941411d903d9328c54a0405490e15003ce53b4916c1825a10b008042b72c351502384100025204687499218c8c230498702291c99154f089c73500406442375007c92404265001514005450441a8d0804471440405b0e22615981330001f400bc3499e47000f45ca232e807c44a89ac3228084c68801940058948b11021e82240c901702a28c400c20cc15458b058d501014894800816895a1b947971c264290f9ca887689ef2c06a968c060c3c5e891320112e00e6607a82a4c98bd10f96a7023576031209581352109812cc080db9e6d1880410716006b000020050c65c3806c080109084b0940d88081942a2504c801101c6188019d45806b4c0800a8108006048088112dce2111647e24967a6344c40418e87c0902c48892425870105102021b149c4418211249e6d01aa25100c9160902280069c3a101904050a0080841085206089b5d012e154181f1f30019cca4955604234710008a30090901c3a8075e10f88a3e0c270470900140104804680428508885b30288ce00122de106440b68c24125011ae0801c95a7882080838520b1b844489122240c31349a004508226bb0b66712410d60e6c0b2e0750511588142a8100c00004018006807210a010888401db907140007c02940c448a7749186313144410121809629b9e1161a20a4372bc6782002a0ff05818f8528064e4264868d08d7e400e0046008408a281b0c241b409ce0200809a243b0438b5608a008465ae35cc0683a23a4a83f068010ca19000014e86b011d140087c92504114001180611c588504888429120516800e402812d43cba108239c2911009a10c040fc83864c0c50040844922c00f16110042b55b7088b8486ac80100b0164122c89004b62005500023c3dabbd0d2950eac00080e20c42283204cdd140821741880109504ab20564c51119e220040261029a11ae2900b108850c2dca0278e107252845811405004c036417700ac82c060027c20000f98041a225a286f641408201820d051f7a824244223a100319e1a9400030510122025b44bc83f6c400521d480116872ac4c8201483051b104b853cd804484e0084831d304706263d14240caf1802802301068a10020a6904906246eac50828465a4540a691cc5d864488700d081841210b294022a8d92280000102810c78b521d05c400068a4040e24880d87a843085034900c844216941880880495d81802040000016a518418a04d0b51501810ab230807617903d28680b02403830455021295649209350b48c10c0b04848710a68eb09103ba3c4c23310584e00da23280a02aab821e121011244430980286c23362415171a6689829422013686c24605cc03961b69d0084d634151e0116612f224000092:Nat).testBit (a%13687)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [3, 3] (9*(2-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word0


namespace PatternRow1Word1

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x40404009000400288240400284014e1820440050022a06600924204120007808c084803800110601004000140120822040024a0601440012085004844401005800000106801401040b800414000850030040a4000002471450902048400110818900200a08104a0a04000420020100c05250080404001004230190080c40040a4261011100a800c154810000402011214400130010000189000100491803004400055100002600000040210002588430028091009800c0240800004882100008000a81060008a06008100028100080005100000800420c10034f8001800088081000100c042200500a090122101000101e100044882476a800000000001a0600402230040241200111804000a800808000000801810013080002020038400090034a081448a09100842078066020e00201042200004900011404e0410590234081005840022004444361804105003012010000000044890881200041040a0412810300001100151242c013040048010039104202290100181892310a0001000c4cc0300081b00040108022000000810102c3000101802008102800c020000401a185a8080040000114136000022100c080088080000a40200020110502300082e014200400808844a0080080680211800b0002000000924200001c80021000f08400801429ac020504403882b4100281120830901401000204100000071b23402a020040040015000180580c000020048410000000020000000080900000a02a0144000211800280485a40480a0010110100020208d59c2002c00007044008800022003880060120c2a0400c00000108441002100001106000200202520a8003040c00a2180289108150088411800062621900b0a60080208102102600002500202000000820401b00101800060920010a004400080480400214003a602190020024046290001800003883421000000404010000000e8b00800101404106045008094030020100214084500e0410005882020280040a0010004980020068400166c2a0a04800402840080190922f00228001820106023b900040483088440446c18830481944204000000400f00a82120240a00801a035002084b808013110290245004b1182a060c25010810111004283481000010000605800000000480240021000080004c040d4046834001302803406000422142422e020a0029421248208004a0020080053ea42000581004a40008410804089400000c245a8000e0020b0280000000380c04205029800582:Nat).testBit (a%7283) != (0x40422000000990208006cc00230b6104023040100201200288020041085004450c0116000400010081008040400120000441206000080401040b10800100a0000808c010000205010613032004c0000c800480002010100100010800013000801000a00d0d01240083200882013000010260140228004110090080513020226002000228b0ac00261208430280400100102013250024040000428a00098031706408014304a0080000041289850003a181820c142a741000204002120800453301b200c0001454000115400008040400610100800a2040000c0c60c50402d00b002281100000001400060408000001b880002800401c000003021c0010194200e0500380012091804c0020089118a03142004001830002000001e05321081500908a40080000000142a00a2ca0401002e0a0a0000800800a00000064a000081008041600000000021004990420001040622d40110000c208400880080000c0080a02a20110010820220100011844420004800422029400880008417c8004001540044089408440d09046308043205280005100028480c4e0000210820004000401c026408051008014100000023a01698181c0014000800080840010412927120220400080260420040b44006000020889300000e802012080001010c000040000008428040080002005400aa4200b90400e19588242a2040030000100018090000920a04640100000820a9040800001030088400130086a01029280c8900020825a000004140008400c00006649941004004010509200050020402000000021004044004009e0000300001001000001028292403401400002d20004080020150820000010c10220800c240104a008022002202e8009004904200205046500480000024000002905080001a4040000081010112c2008007000c00080008910b04000048500040a85000a0a0b002017041840004103000a013000201081004201810020480009a02300f00400200020402000200006418293003000400000200101000895518000121142805f020a040021018801041001c02840000408280a0000804a00044018244200100400400080c830c04002080e0102200020b40c2515010020000262045110020827a00100400500040038058002002840008b004100004110400085038008013010080c09228001810050024c00a0400001410800051821000008001030018800060000003114c104000529040200200423004104c42002060480210400000b00280800500:Nat).testBit (a%7297)) != (0x1100c08009a00601001420012850422e49400440020140204483420448180c8004002020620022010008000006088e00231028001080008000000000308040004001002200041060020420001000940402040600000c0082a1280240400020610000084a008204249007a000108420200000003602064000c2880100380024000420203460041124801800041102400040022860088490a10628251100404100200c0021804010002404a164480280044000900680010000021800080401080040004e80020040090001c040080589800120094809040804000000003001844004806020000881c201c30000840098410002100080120208104042010288500d00201020500000100200000248200000000022000140020502010200098010081000200001000100000496000042d000a8003900801838220080042e0c08001008240000c20082464000010041020484045002010000000040002200000420800088200400001800b00004110c0320200000000a080002904040049090200200618184000388002008100064416802100000d0102002000600000449c204010000a04080000898008284230004a00068000900000c040c0000002282000080900140a046300c00060400100022200020c001010200000058080029203304004840120600200002414a0022024881050840024001c45084064002080001000800c02124200000421000420004030204a4002000108105001000a421200042100003c2034841544402050010800208505020084803082000008431400c8004400808600002040290010020004810008b1100382200108024010000219142000081400001820c004421202380021c4840c8c00022420012014101028102226802012206010082411002020100008cc0a002800104810047860080c82fa0082410190000001008808020084400010404080300460800820232801200000402040142050004408000010a60002180a08002000081410100044000210b25000408820908128201012060216441068362002404023004028c00181010102000000940210060232101842418520b42180000800d01080100010448080224214080000104001000000011020000000008000024447004000800020100910a010034600301200000020000a4000011020cc00c0021044400060810130123901a00086841002005301100210007160100000120400204e90444a200120061c2028600024040042830880000040400801b0202000850e80:Nat).testBit (a%7307)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [9] (9*(2-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word1


namespace PatternRow1Word2

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x104c288990540801000000144500113240081041018281800808e0082201d0494420405c0200020200045308022110200010054800424001884080004008810450202a126514034004000460417054128040009c488240000024440110000001f2400840091499e00a3204080126001e0745000a0000101401020000102000b06009480180c89440860020981002041254242040020002800000140324041000011100000680001063002024005010504490121020a140040e0894881114440001032000010050410010c00808000120b800020802a100c50100080080202000180302021621110004210830018492c08004000202408000b0040100802010870040010411400062406c0941880040c102000440400a0000400811000080000220204000010008521c004022641005840020480022010000001a1101649040c4000400880c1020071044020000c000425180000008404068083084102080b30b0206080000809063109000440000001601040244a200840008009094122804206020030012000088800000508200080224100449000ca02108408102a00400802690c0200040081308027110c000002284902840020444086020801000809080408044200c501031a09002202050180064020e010000009400018c17043a004000401e060e044200003804020000100002840011210101080000a14283dd0018b040e25000408108540040019200430052000c400031050002820000602008680c3082020622040099026010148c800140020a4088412482830000020c0000090000013000000008060500120052000808010000248008140000100041010020188820400841315001400200401c14000a1a000414a8264008000008620002400a4021081280d00009c10901201029000404c0b8414110010002c20202980100000268101010440002208a0000000810c10101021008010001a40201000840f0401a08490200840100044012044860008202d02010c08000240d0000190832008d0084234002002000300344400201300a0002000800840182800110420a41000054600110006801802a06180148020cd400802800008030a4d00100400a842808008200008300004000010820005182000000a009400004108208010260a0ac20017022814420000020010000400d90088d0001101000881242000278150044d0080aa422200841592002890000c402048c890080000012800a00a000018008202612000002002a4804612230000:Nat).testBit (a%7283) != (0x4040004000000804024040000100222004ca34a1002810844445040000400001006c0100100180c0080001000005092000004522081000000c905022a2004008080101002004040201a430080200205150a00080800220000500c880040020080001003a4048020004280080020600048015000246081081101008404c50a0023020400040022020100000610068081000020110000800014003900a112000800102010000c4000842130880b82100020832008000188000080110100944001400058108914088e0000100800100400000a200002248002b4006a72004050400003130041421a0100608100044123000204200043002000040000620000072e452000410b06600808c040041082110800820010201454000e103000000940000c10804400100a440608a0058810002288269000018808210a2008008304c00008d2020460010000001d8002250004008a3212a000018203c432508000008902002a085301102014000a0010000444001a04404501a01cc38010100809000040aa2008883314200c021601014400002000000842c80180000088018098811051020200424700080000108820490004000002801c1630901e2e200042004600000000003041808000b8085020c020002c018800082800520000009080808004280200a0804028000000000402004213000c80100000804000060003080000494007420014004300830a68000804800600c020c0000204c02198018c003000205982038040040240a91108400004a04600800200c1402060c0081210432208200100000026010c000060000549020020003108028500500000c032440008012010a8000298000001100582401068000021000020cd800100890002145200410e100a0c83000490218180100f22010410c00c41000600b08400821048984101e0a4094004800100860000040108240880e08004112b5301100a0200004a8008004a0801002084304149010080004084001a0010002200851019a100101001801000300840421400420000080112021000020001000038000000004042033000290008c0c08a05388000724a0008000410048840811000202c8848042439880300110088084010064483000502002090008400204003411404000000010020008010014201088102400200300c00270042001020061080000180200001001460020581040980001801002450884001c0118002c0000010040050251e024004100004412c022b000800c80e02314810001b:Nat).testBit (a%7297)) != (0xa030c0102040006102008000000100c020003100240012a00c30000002080820040c000808000020040208000000823840420a070018860110400e0001001100022000400014848021451028000910042540001c00002012a4210010000b300014490200a000024002060001803800000200000020000230021c108800d000800200006000040301804000901040013884241002808144100000210002240102708144010024002200002010a00010240141c08082c0082000900818004004003420080021008410500a040006140045402012200449800820000043020b908208002021000011a201480000003084a0001800054600108000081054640a028431002a00808443002800003c0810209000400044440c04000404120000411008410280000020340002810001000c4100911800000000124004000000608a10200032420080020025201001052b000100406c0900c4000000000400c100103323262d400020048010008040910088080942060090510001004400300840003804001d4812009a001000404002400008000082200203000a000002105000021002151010000208000007222102004000500a4084044100000080da04280840600420010004030c1a4000000a20102004018000d08820200410080101030082400011000801016401120002400500007100040200440280445002080080c080a00404400000000024000000c42c005902010210005000030204c2480c0200000680360001204049422040400240a0841002048001200002000a1014111819000102aa02040201014000120045a0800590d0070020c50028018402410402004022801400404040300e280000911d40560044000000866005041c200008090205100a21401808000000010421089544a20098420021018027500600001240441210b01041002e04955108400820004c006800000060809150080090863000000447000018013000200003279a04001000020820104c2400040518021310000a4108a00000c2440000580088004112200006000810c0200220440200ca001210af82000c0000440808210110002402020020c00800042000418480c1003402521a40200300604400080200400000208000110e00c0000040a240415405410300010012000008130040400008000644004e5630001002020901402004118000809a0000800000200218008000000000a00470860108084903040101000c1028900010040144008014000088400400208000430504:Nat).testBit (a%7307)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2, 2] 0
def right (p : Nat) := visit color [6] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word2


namespace PatternRow1Word3

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x800020201a10009a00012001a810020828004000007a0000286804008002250410000c8400018400102024820420108100080000000020400c08040020072100809000021000204081058000010010000800000024a820000a0100000000260004000440000a00000200020020040004004000000040080404208100a34000000090000080010000200800004804040000808000411050002924d00108108021002000020048000024000c0201100000080018042830100800080044100000100000204020822005e0401080020440023020448004000090022018814000922002800820880806208040041201010424810022000204008025280800c0421018402090118c0040000040200108902000000001000000004880000000060000000002080450141010021400000800685a602005002084000000000000011200000640000020000900000080000000004000a000420000100184020000000400000004008000011000800020008a01020840020000000004031273020020000000020501200040008272820048040041800040581000a000d010114002040320800000001008000a0821000004108800000000000000801001800889000008000380100800430000a0000204000c0402210820008146000800000200002004a0110000800010001549009006000580842000010080000300020000c8080002040002084011202c0001012010402200000000004a00180000008041130100044000800400088840004002011a08028020870081000000000013000200400020009144a8850a00000000000b840023a02400080102420c80002040098040002122000000210000202a000001b00028a0900000058040020080200020080144004000c00010020003000a0200180860040408800880000000002045000200040000004440001040241924200003004042001400450120012000000001008200000023000008000010000100820008400468a400000800002000000000a06088000680c00d0014a2001000000402010004041080800880a8203020210200840210190040200200088200200800380000450000000012000089080604000000c810000000004000001001000040008800080010ec0000424040010183802000000201644200808022c0010282000005602008000a840011a800020080101406008880401000080006001800620900004000830042000802510160400000804001000200020040108400100080100c0c0000200000090a0416a0001080002032c00280000000008800800c0080000200200008400020210840082801c00801011102080020100004001000003020340100000000800004002003800008470018408c00040000030020110000001004600000000200a08a000000000071411c0002048408000180800008004300000004000904032001000000141040000004410000500030242201401000809028009804000800000000000018908824200000202086020304014000089200340220002040002228500900000001c40040004030020810100800000000002008800404420000a80200018211020082008041864a00400400010040000341300022006000100800010000004000104804000800004002050000000010035804808001080080000000c1000090042129000004040000820000080000000011600000200040280002000c400f800000100800000000200d0000c120320001000108020218004c0100140000400130000044000000020a01400000208404002008000002821012000190006030c220041002108000010000200000032000000083004002002001020000020828014000b0058201000045000100400010a0180230002000002000a0000000060c021044140000200024050000300000400002010300400020e00208118000241100812012420090040002040000290210230c1000820100000000480c0011a8000010004104000004201004220001000008000000005800103000c000000020080284000209000060122120820806000000000900008000028000400000001010930402004ac0100004021800005020011200008001108001020001400010008100000000405c00000211000402000040080000020002001001410000040a24080000a0308880001000804402006200001000000080000208000002000010400210000001000100000000000042000000203008824001040840040840068008040b200908002903000100600008000800042400000081002a00000000180300008009004000004002048000010000800000a0280410400a000000901008000001208000610010000080b82400004000000800200000001900000:Nat).testBit (a%13679) != (0x420c084210c00080000080008000512051000001028210892280200a0000000000006220142000a820000002022410000002380c100000104100000009000002001420002000401208000014020020884010000034840000205000002440004006001000000008000404200c0a0080020401c4000100400030000b00800100109000000100400104000000021001004080000800000081008020800040020004008880080000000000000002010004003000000020002420001000210000208201808012006800040022042400000000002108031000400010000c060400400402001001040200a220000000204000200004a24201101c03001000000002000000000000000000140000010100140018020020000800010000000411000020004050080000412082030022000110000220000000900440002200040000a00000c04012c0000299110020048080000021600820010004000004600080000480012000000000481000a40000008004120000090000000004400000248010000500400800000001880000530450800000003400080400040401cc082000002020000002400000000060008000042000029048800885800800400000200000000a0004460800100000000105004350028429000088000000000000000940401030100c00000000000020000010420008880002040804038022231008024208012008000009080200088001040408000110208000080400e000000001040100008000100600008010000200000000480200464060040800000040281000804000141614090022010a3040a001402000100041002000841e000200038400841080204000000800484201001010200000003064a1a0800080186083001000000120000000828260400010101408401011a00000000820000000446140a40a0b80444084020050810000400000000080011880881004008000020202105100800000002000280800104c400600890000404004080002030804800010200000240201200081080008c00184000102004400004401118080a0000040200020a00000021044040090410040000400008000000004200108000000400080001430081000200404000d000302000029040204000010121007002012800000004284000100a004018220010000a00012000204180510251800000100201004000040008010000084080000060020020000100040041600008000051000000018002020000000000100c2000200000004000100000000002040100042000812000008000220410000101800000800800808002020000010000000460002002004294505080000024610005200300011808c20820100001000012441404a000001000210000008000084888000060100000000480805000001204e201401400024600411058210060400000200000a0200101000028e0014200104210800009180200002840041650010020901000010100001412000000a0000410020082000402812000091800200002102400404200400000000000047080008010200023000002102083000040000080000000020000881318200004800540000442800484100040000020003000300100010000000b21840300020100002200168001000008000000025000000700041000800008000040402000008200002001001000002210a0000084080000030802500000000000000040810000000000000500404100010a000204040080000100010400000004860420002900400000108210000110001000414000150284002000400810804400002000000000000000400000840001080000000000400000080020002008410002080000404100800c602048000075010000000906801008140c0240020000c5010200101002000019c0047820000002000100400400040000400804822010000000400500a04010020000010400180102000022000510010004000010000c0000044001000012a00300000000000091108c0806440004000020401240020200000201020008ce2008000040000104200982008a000089800048040442004012030140098008010021040400010064000428980000000a00010040000820480040000000123000140000000200808001003040044200428080a402002000020860200000001400820000004c0200000831040000040109410200040004008100050008000840000000080040000140000452008400000000000020080160400005004000a0100020900020000000002000001218808040002110a00000401202011c0200802014a002020152200060000080240100901080148021005864000008100000018804100000000040001000000620202004004000210102100008:Nat).testBit (a%13681)) != (0x10020002200000a103402040200081000100402000188045010020000100808004020408020a088000200020208028010000000004008410048200580410380000002000000000050001000011040004160020020e280500040000011000002814000000000a000440000020000324880000000000008221421104020400008140004000004034480002080000000804001c0004004000000840000000058800081010008008108000000006000411080001060010090202048040404001000400020010000000402000006000083200110100001000003480200000048002088220062000400044004002100033000608000404901008200004c0650840000302083000a02040090000e0024080100020000410200301000200288040080286080002e000000112000408000081000008004004110940a845201000000000808000401060100a0400001400c1008010810200020840000080010000046016200180484800a600820240080080c0040c2801048000000080200224800000048900080000120000000000005040000000010404010400044114800005c00014000201000000804400810100080050000040a0040002000410020080000081000182804400010a8800200080092422204008820002800901c000000040044000500100c10340002000000001a070000400800a800080100150200800481204000000000400041000404080001040a088049020008800804200000002000d1640050081800110b810000010281000020000000b10000400900e000000000000000640080200002120002d9100182000000020c0000010200000008004010004500000000800020000000090560014020000800800400000000000020010000800020000040080a02808000001400000601000000200000100801000000000408041046020004080006000400520000400012222042000410400210125c000000000090008000c22612080000000000010c140100010004401000040000a00108002000000014040008400208410000065014440381000000441810000a002200402c0020200300200044404040000000802040000920d0010010000000008000020040180000000400000004200008000002006000200000040000800000000098060123800a004040000000000040004400084231080200d11400001000100001000000000104050000a00000010100060020840800980001402092000012001802200080001044005008100000800404400000000004007000400020006000008040007000004180003900001000040100200001000200004008000080002002802110a242000000001001480c02000a0401000800120000422000000008000240000040220210310044110404004034230040080a00000018000100008208640400082004080000c0000800000004000800010280240098020015000092a00800800c500000000800108850000010000040d00000000005000000016005000001800040004000a820000800000a00000000026304004000000400024100000090000010001000200081000000000000000088200104002808042800000120000014804800000101400100440020200024400208000080e81c08001800008100020314200000026220000508200000004004020080800420028250050e00008081018000220000650888080400001020000000024000000400000200020860400000010884022040211008440100000020a1004101a2004024030108000044002c000222000000263009090000010026000420000500804000424184000000800080020001440000000000400000000002000c00000000040008800001000480010020060c000020900420800000006101800620000000002080010048021826001080300801c0800001000000060800001002100000000008220820840001803002100000000002000020044601030002000008031804060808080020100000060010820020020001100008000200080004080000000020a80500800002418000402000040000028010000000200400900000002004000044029010020000a400010090044090044240000044000000108c00028a000005000001081000008100640010161108200480000a8090804800100000600002000000920000400408002000000010000000021000800880040004000204c80000040000400020030000008350050004840400000200410000000860000800220050000480012000820002000400200000204000040c0140018001040012000080001000500141104000000000000000188000000400010000010280008000054000030001000100008004420205000002211410000440204:Nat).testBit (a%13687)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2, 3] 0
def right (p : Nat) := visit color [4] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word3


namespace PatternRow1Word4

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x1022569081401940a48013e87b90c100342016a60203d90288349371802140464113129da404009943178cb0c00907a8c527d1d32440cca454a09da9a9b13b0c06081a08184848e68e0498806232f326c80011248225a03a0dfc0602816935099005743900042155b05ff0b12cc152:Nat).testBit (a%887) != (0x221bb0267c1808e60014006036a4184380814a78602691043811a813b24488123421a7dd15c4671c020852866050ac224300d9890c1502c80048490c51400ac0604bada6b422233b064e1c0d1020a624004041cb194336710424ccf670520c040030690741c10216064080d00921050a3ab:Nat).testBit (a%907)) != (0xd18478b0960bf10462922a0fab03009022919f10dc108808464105215282208854c44406147d006829424023f0d292e80231005438a1a779c4544207481c804054cb0c0a6c7826044d0ec1d85b056e49e000681c41461e032802208444a0427cd504530a1208c029e511204c02c6431019d:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2] 0
def right (p : Nat) := visit color [9] (9*(4-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word4


namespace PatternRow1Word5

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x18c20e027e0252d10c890048102845945010930bc0704910498bc0017082880449c2003102488318301916105a1b028ed20ba61112459db1584e1891620890200a48720420040528521824841849104836c4a2560:Nat).testBit (a%673) != (0x1513a18e41f02324c6e98dde1ae1041d042804204d002008e9a208e1458230a48e241368225000c2112029140400e0042441806d91ecb40704a4081010022468ac1a03fa800248c5520c04200c40c00503852d010:Nat).testBit (a%677)) != (0x4800902480002ac40200da0f38c022085c0849846843282326b3094303156429500b9c64004b20243a001a003c040820a093548228c2002c2f6826014060020a829030145124a33f0aa05840c242a618208c8048608:Nat).testBit (a%683)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [2] 0
def right (p : Nat) := visit color [6] (9*(6-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word5


namespace PatternRow1Word6

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x232840fb4828c851085a60fa303238100b14c420010ce0913a239084d204b7162a703420600a81864440084911064138b0a020c4480d9088181e0010618ac8aa243406d317aba278a410806a880201e422491a22312004a2ec620b190590868310f0dff1c12fc902bd8308628ec704:Nat).testBit (a%887) != (0x4851124401049e13c060291001c0472f8c409b82b0040c2c085a320214ab4700da441482ba422023d6c102fd50a0390008a996ac75240c48064ee4323c3684851c6230242d309cb6d323896b03470119001468241c0605223c3785e58088b2148807c59ce148044ca0507000803b1b220c0:Nat).testBit (a%907)) != (0x40484413044d0090f003f43044110064dc05204248dc78130d59080b484011dcc067a8195c2650041418140024636214110402ec0100a001008ac14848061550160140e3412c20002378809823244a70a10cbae481420020408b54c718e553074d0e8491db904df09d4a404430a96600706:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [3] 0
def right (p : Nat) := visit color [8] (9*(3-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word6


namespace PatternRow1Word7

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x30828c67148a5340061e21681108b1ca122123a61a18b3079b2a72d8101d9872482c4290b5d2004840f4844580e05e222590d2e20e3248980811b04f692c1b615dae11a841040a01442080afed36aa0021104000210c3d9983ac12c0489b32405c6e4823579e2144b0c08129780430:Nat).testBit (a%887) != (0x24851fb27c085648dd7d003a1018624e405151280eb1104945105000d35b24ac9b1b34d4380eb10781681a0c240e4d70b505a1702005a891b074040def03111159a94f1231898ea825296221f8b921808410b8fa040c0b2760128803235cb591811890ad88cb024282196013a390428129c:Nat).testBit (a%907)) != (0x101be4101bcf082c1635548158aa014698001762a011809500408239d480430b1009c8868b0286209981e5a18807142521ac5c008000881425f8801008822850cc0a808188c8304a24115c04d6a2611484029042d1c3a08f45f0400000b0b0051587107ce9cbe24107320148311554802330:Nat).testBit (a%911)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [3] 0
def right (p : Nat) := visit color [6] (9*(4-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word7


namespace PatternRow1Word8

def modulus : Nat := 458723083203
def powers : List Nat := [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000, 10000000000, 100000000000, 82553833594, 366815252737, 457090944949, 442401700663, 295509257803, 202754078812, 192648455308, 91592220268, 457199119477, 443483445943, 306326710603, 310928606812, 356947568902, 358414106599, 373079483569, 61010170066, 151378617457, 137616924961]
def visit (f : Nat → Bool) : List Nat → Nat → Bool
  | [], a => f (a % modulus)
  | d :: ds, a => powers.all fun p => visit f ds (a + 9*(d-1)*p)

def color (a : Nat) : Bool :=
  ((0x40000800605000485804000120000410040000401000500840810000000a2080800040000000020400800064010000000110800024200000:Nat).testBit (a%461) != (0xc0044260018002101000000040000000008000800000000808023080880200000440000000102802000062000000000000008000002280400:Nat).testBit (a%463)) != (0x402000000090010100400000000402204000000000008002900080000020020000002808002200204080a880000000098000000b0000022000:Nat).testBit (a%467)

def left (p : Nat) := visit (fun z => !color ((458722506403 + 2*modulus - p - z)%modulus)) [8] 0
def right (p : Nat) := visit color [] (9*(9-1)*p)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_0 : left 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_1 : left 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_2 : left 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_3 : left 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_4 : left 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_5 : left 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_6 : left 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_7 : left 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_8 : left 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_9 : left 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_10 : left 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_11 : left 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_12 : left 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_13 : left 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_14 : left 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_15 : left 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_16 : left 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_17 : left 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_18 : left 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_19 : left 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_20 : left 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_21 : left 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_22 : left 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_23 : left 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_24 : left 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_25 : left 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_26 : left 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_27 : left 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_28 : left 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_29 : left 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem left_all : powers.all left = true := by
  simp only [powers,List.all_cons,List.all_nil,left_0,left_1,left_2,left_3,left_4,left_5,left_6,left_7,left_8,left_9,left_10,left_11,left_12,left_13,left_14,left_15,left_16,left_17,left_18,left_19,left_20,left_21,left_22,left_23,left_24,left_25,left_26,left_27,left_28,left_29, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_0 : right 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_1 : right 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_2 : right 100 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_3 : right 1000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_4 : right 10000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_5 : right 100000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_6 : right 1000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_7 : right 10000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_8 : right 100000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_9 : right 1000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_10 : right 10000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_11 : right 100000000000 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_12 : right 82553833594 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_13 : right 366815252737 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_14 : right 457090944949 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_15 : right 442401700663 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_16 : right 295509257803 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_17 : right 202754078812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_18 : right 192648455308 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_19 : right 91592220268 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_20 : right 457199119477 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_21 : right 443483445943 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_22 : right 306326710603 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_23 : right 310928606812 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_24 : right 356947568902 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_25 : right 358414106599 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_26 : right 373079483569 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_27 : right 61010170066 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_28 : right 151378617457 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_29 : right 137616924961 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem right_all : powers.all right = true := by
  simp only [powers,List.all_cons,List.all_nil,right_0,right_1,right_2,right_3,right_4,right_5,right_6,right_7,right_8,right_9,right_10,right_11,right_12,right_13,right_14,right_15,right_16,right_17,right_18,right_19,right_20,right_21,right_22,right_23,right_24,right_25,right_26,right_27,right_28,right_29, Bool.true_and]
end PatternRow1Word8

namespace PatternTop
open LucasSparse PatternSound

def ascending : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a ≤ b) && ascending (b::xs)

private theorem asc_true {xs : List ℕ} (h : xs.Pairwise (·≤·)) : ascending xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have ht := List.pairwise_cons.mp h
      simp [ascending,ht.1 b (by simp),ih ht.2]

private theorem mem_words (xs : List ℕ) (h : ∀ d ∈ xs, 2 ≤ d ∧ d ≤ 9) :
    xs ∈ LucasBalanced.words xs.length xs.prod := by
  induction xs with
  | nil => simp [LucasBalanced.words]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hpos : 0 < a := by omega
    have he : a-2+2=a := by omega
    apply List.mem_flatMap.mpr
    refine ⟨a-2,List.mem_range.mpr (by omega),?_⟩
    simp only [he,List.prod_cons,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ hpos]
    exact List.mem_map.mpr ⟨xs,ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),rfl⟩

private theorem count_lower (xs : List ℕ) (hd : ∀ a ∈ xs, 2 ≤ a) :
    2^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (hd a (by simp)) (ih fun x hx => hd x (List.mem_cons_of_mem _ hx))

def classified : List (List ℕ) := ((List.range 7).flatMap (fun n => LucasBalanced.words n 72)).filter ascending
theorem class_values : classified =
    [[8,9],[2,4,9],[2,6,6],[3,3,8],[3,4,6],[2,2,2,9],[2,2,3,6],[2,3,3,4],[2,2,2,3,3]] := by rfl

private theorem member_class {xs : List ℕ} (hg : xs.prod=72)
    (hd : ∀ d ∈ xs, 2 ≤ d ∧ d ≤ 9) (hp : xs.Pairwise (·≤·)) : xs ∈ classified := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨xs.length, List.mem_range.mpr ?_, ?_⟩, asc_true hp⟩
  · by_contra! hh
    have him := count_lower xs (fun a ha => (hd a ha).1)
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  · simpa [hg] using mem_words xs hd

private theorem from_word (t j : ℕ) (ps : List (ℕ×ℕ)) (l r : List ℕ) (color : ℕ → Bool)
    (hp : ps.map Prod.fst = l++r)
    (hl : PatternSound.powers.all (fun p => visit (fun z => !color ((t+2*q-p-z)%q)) l 0) = true)
    (hr : visit color r 0 = true)
    (ht : (t:ZMod q) = (10:ZMod q)^(j%30)+amount q ps) : False := by
  let a := ps.take l.length
  let b := ps.drop l.length
  have hab : a++b=ps := List.take_append_drop _ _
  have halve : (a.map Prod.fst = l) ∧ (b.map Prod.fst = r) := by
    constructor
    · change (ps.take l.length).map Prod.fst=l
      rw [List.map_take,hp]
      simp
    · change (ps.drop l.length).map Prod.fst=r
      rw [List.map_drop,hp]
      simp
  apply PatternSound.excludes t j color a b
  · rwa [halve.1]
  · rwa [halve.2]
  · rwa [hab]

private theorem powEq0_0 : PatternRow0Word8.powers = PatternSound.powers := by rfl
private theorem visitEq0_0 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word8.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word8.visit,visit,powEq0_0,ih]

private theorem lcert0_0 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word8.color ((271881382654+2*q-p-z)%q)) [8] 0) = true := by
  rw [← powEq0_0]
  simp only [← visitEq0_0]
  exact PatternRow0Word8.left_all

private theorem rcert0_0 : visit PatternRow0Word8.color [9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_0, ← powEq0_0]
  exact PatternRow0Word8.right_all

private theorem powEq0_1 : PatternRow0Word4.powers = PatternSound.powers := by rfl
private theorem visitEq0_1 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word4.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word4.visit,visit,powEq0_1,ih]

private theorem lcert0_1 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word4.color ((271881382654+2*q-p-z)%q)) [2] 0) = true := by
  rw [← powEq0_1]
  simp only [← visitEq0_1]
  exact PatternRow0Word4.left_all

private theorem rcert0_1 : visit PatternRow0Word4.color [4, 9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_1, ← powEq0_1]
  exact PatternRow0Word4.right_all

private theorem powEq0_2 : PatternRow0Word5.powers = PatternSound.powers := by rfl
private theorem visitEq0_2 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word5.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word5.visit,visit,powEq0_2,ih]

private theorem lcert0_2 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word5.color ((271881382654+2*q-p-z)%q)) [2] 0) = true := by
  rw [← powEq0_2]
  simp only [← visitEq0_2]
  exact PatternRow0Word5.left_all

private theorem rcert0_2 : visit PatternRow0Word5.color [6, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_2, ← powEq0_2]
  exact PatternRow0Word5.right_all

private theorem powEq0_3 : PatternRow0Word6.powers = PatternSound.powers := by rfl
private theorem visitEq0_3 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word6.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word6.visit,visit,powEq0_3,ih]

private theorem lcert0_3 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word6.color ((271881382654+2*q-p-z)%q)) [3] 0) = true := by
  rw [← powEq0_3]
  simp only [← visitEq0_3]
  exact PatternRow0Word6.left_all

private theorem rcert0_3 : visit PatternRow0Word6.color [3, 8] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_3, ← powEq0_3]
  exact PatternRow0Word6.right_all

private theorem powEq0_4 : PatternRow0Word7.powers = PatternSound.powers := by rfl
private theorem visitEq0_4 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word7.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word7.visit,visit,powEq0_4,ih]

private theorem lcert0_4 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word7.color ((271881382654+2*q-p-z)%q)) [3] 0) = true := by
  rw [← powEq0_4]
  simp only [← visitEq0_4]
  exact PatternRow0Word7.left_all

private theorem rcert0_4 : visit PatternRow0Word7.color [4, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_4, ← powEq0_4]
  exact PatternRow0Word7.right_all

private theorem powEq0_5 : PatternRow0Word1.powers = PatternSound.powers := by rfl
private theorem visitEq0_5 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word1.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word1.visit,visit,powEq0_5,ih]

private theorem lcert0_5 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word1.color ((271881382654+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq0_5]
  simp only [← visitEq0_5]
  exact PatternRow0Word1.left_all

private theorem rcert0_5 : visit PatternRow0Word1.color [2, 9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_5, ← powEq0_5]
  exact PatternRow0Word1.right_all

private theorem powEq0_6 : PatternRow0Word2.powers = PatternSound.powers := by rfl
private theorem visitEq0_6 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word2.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word2.visit,visit,powEq0_6,ih]

private theorem lcert0_6 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word2.color ((271881382654+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq0_6]
  simp only [← visitEq0_6]
  exact PatternRow0Word2.left_all

private theorem rcert0_6 : visit PatternRow0Word2.color [3, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_6, ← powEq0_6]
  exact PatternRow0Word2.right_all

private theorem powEq0_7 : PatternRow0Word3.powers = PatternSound.powers := by rfl
private theorem visitEq0_7 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word3.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word3.visit,visit,powEq0_7,ih]

private theorem lcert0_7 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word3.color ((271881382654+2*q-p-z)%q)) [2, 3] 0) = true := by
  rw [← powEq0_7]
  simp only [← visitEq0_7]
  exact PatternRow0Word3.left_all

private theorem rcert0_7 : visit PatternRow0Word3.color [3, 4] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_7, ← powEq0_7]
  exact PatternRow0Word3.right_all

private theorem powEq0_8 : PatternRow0Word0.powers = PatternSound.powers := by rfl
private theorem visitEq0_8 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow0Word0.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow0Word0.visit,visit,powEq0_8,ih]

private theorem lcert0_8 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow0Word0.color ((271881382654+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq0_8]
  simp only [← visitEq0_8]
  exact PatternRow0Word0.left_all

private theorem rcert0_8 : visit PatternRow0Word0.color [2, 3, 3] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq0_8, ← powEq0_8]
  exact PatternRow0Word0.right_all

private theorem powEq1_0 : PatternRow1Word8.powers = PatternSound.powers := by rfl
private theorem visitEq1_0 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word8.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word8.visit,visit,powEq1_0,ih]

private theorem lcert1_0 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word8.color ((458722506403+2*q-p-z)%q)) [8] 0) = true := by
  rw [← powEq1_0]
  simp only [← visitEq1_0]
  exact PatternRow1Word8.left_all

private theorem rcert1_0 : visit PatternRow1Word8.color [9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_0, ← powEq1_0]
  exact PatternRow1Word8.right_all

private theorem powEq1_1 : PatternRow1Word4.powers = PatternSound.powers := by rfl
private theorem visitEq1_1 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word4.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word4.visit,visit,powEq1_1,ih]

private theorem lcert1_1 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word4.color ((458722506403+2*q-p-z)%q)) [2] 0) = true := by
  rw [← powEq1_1]
  simp only [← visitEq1_1]
  exact PatternRow1Word4.left_all

private theorem rcert1_1 : visit PatternRow1Word4.color [4, 9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_1, ← powEq1_1]
  exact PatternRow1Word4.right_all

private theorem powEq1_2 : PatternRow1Word5.powers = PatternSound.powers := by rfl
private theorem visitEq1_2 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word5.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word5.visit,visit,powEq1_2,ih]

private theorem lcert1_2 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word5.color ((458722506403+2*q-p-z)%q)) [2] 0) = true := by
  rw [← powEq1_2]
  simp only [← visitEq1_2]
  exact PatternRow1Word5.left_all

private theorem rcert1_2 : visit PatternRow1Word5.color [6, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_2, ← powEq1_2]
  exact PatternRow1Word5.right_all

private theorem powEq1_3 : PatternRow1Word6.powers = PatternSound.powers := by rfl
private theorem visitEq1_3 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word6.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word6.visit,visit,powEq1_3,ih]

private theorem lcert1_3 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word6.color ((458722506403+2*q-p-z)%q)) [3] 0) = true := by
  rw [← powEq1_3]
  simp only [← visitEq1_3]
  exact PatternRow1Word6.left_all

private theorem rcert1_3 : visit PatternRow1Word6.color [3, 8] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_3, ← powEq1_3]
  exact PatternRow1Word6.right_all

private theorem powEq1_4 : PatternRow1Word7.powers = PatternSound.powers := by rfl
private theorem visitEq1_4 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word7.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word7.visit,visit,powEq1_4,ih]

private theorem lcert1_4 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word7.color ((458722506403+2*q-p-z)%q)) [3] 0) = true := by
  rw [← powEq1_4]
  simp only [← visitEq1_4]
  exact PatternRow1Word7.left_all

private theorem rcert1_4 : visit PatternRow1Word7.color [4, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_4, ← powEq1_4]
  exact PatternRow1Word7.right_all

private theorem powEq1_5 : PatternRow1Word1.powers = PatternSound.powers := by rfl
private theorem visitEq1_5 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word1.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word1.visit,visit,powEq1_5,ih]

private theorem lcert1_5 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word1.color ((458722506403+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq1_5]
  simp only [← visitEq1_5]
  exact PatternRow1Word1.left_all

private theorem rcert1_5 : visit PatternRow1Word1.color [2, 9] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_5, ← powEq1_5]
  exact PatternRow1Word1.right_all

private theorem powEq1_6 : PatternRow1Word2.powers = PatternSound.powers := by rfl
private theorem visitEq1_6 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word2.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word2.visit,visit,powEq1_6,ih]

private theorem lcert1_6 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word2.color ((458722506403+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq1_6]
  simp only [← visitEq1_6]
  exact PatternRow1Word2.left_all

private theorem rcert1_6 : visit PatternRow1Word2.color [3, 6] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_6, ← powEq1_6]
  exact PatternRow1Word2.right_all

private theorem powEq1_7 : PatternRow1Word3.powers = PatternSound.powers := by rfl
private theorem visitEq1_7 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word3.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word3.visit,visit,powEq1_7,ih]

private theorem lcert1_7 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word3.color ((458722506403+2*q-p-z)%q)) [2, 3] 0) = true := by
  rw [← powEq1_7]
  simp only [← visitEq1_7]
  exact PatternRow1Word3.left_all

private theorem rcert1_7 : visit PatternRow1Word3.color [3, 4] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_7, ← powEq1_7]
  exact PatternRow1Word3.right_all

private theorem powEq1_8 : PatternRow1Word0.powers = PatternSound.powers := by rfl
private theorem visitEq1_8 (f : ℕ → Bool) (ds : List ℕ) (x : ℕ) : PatternRow1Word0.visit f ds x = visit f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [PatternRow1Word0.visit,visit,powEq1_8,ih]

private theorem lcert1_8 : PatternSound.powers.all (fun p => visit (fun z => !PatternRow1Word0.color ((458722506403+2*q-p-z)%q)) [2, 2] 0) = true := by
  rw [← powEq1_8]
  simp only [← visitEq1_8]
  exact PatternRow1Word0.left_all

private theorem rcert1_8 : visit PatternRow1Word0.color [2, 3, 3] 0 = true := by
  rw [visit]
  simp only [Nat.zero_add, ← visitEq1_8, ← powEq1_8]
  exact PatternRow1Word0.right_all

theorem no72 {t j : ℕ} (htarget : t=271881382654 ∨ t=458722506403) (ps : List (ℕ×ℕ))
    (hg : (ps.map Prod.fst).prod=72) (hd : ∀ d ∈ ps.map Prod.fst, 2 ≤ d ∧ d ≤ 9)
    (ht : (t:ZMod q) = (10:ZMod q)^(j%30) + amount q ps) : False := by
  let cmp := fun a b : ℕ×ℕ => decide (a.1 ≤ b.1)
  let ss := ps.mergeSort cmp
  have perm : ss.Perm ps := List.mergeSort_perm _ _
  have pmap := perm.map Prod.fst
  have hp : (ss.map Prod.fst).Pairwise (·≤·) := by
    rw [List.pairwise_map]
    have pair := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c hab hbc; simp [cmp] at *; omega)
      (by intro a b; simp [cmp]; omega) ps
    simpa [ss,cmp] using pair
  have cl := member_class (pmap.prod_eq.trans hg) (fun d hh => hd d (pmap.mem_iff.mp hh)) hp
  have hsum : amount q ss = amount q ps := by unfold amount; rw [(perm.map _).sum_eq]
  rw [← hsum] at ht
  rw [class_values] at cl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cl
  rcases htarget with rfl | rfl
  · rcases cl with h | h | h | h | h | h | h | h | h
    · exact from_word 271881382654 j ss [8] [9] PatternRow0Word8.color h lcert0_0 rcert0_0 ht
    · exact from_word 271881382654 j ss [2] [4, 9] PatternRow0Word4.color h lcert0_1 rcert0_1 ht
    · exact from_word 271881382654 j ss [2] [6, 6] PatternRow0Word5.color h lcert0_2 rcert0_2 ht
    · exact from_word 271881382654 j ss [3] [3, 8] PatternRow0Word6.color h lcert0_3 rcert0_3 ht
    · exact from_word 271881382654 j ss [3] [4, 6] PatternRow0Word7.color h lcert0_4 rcert0_4 ht
    · exact from_word 271881382654 j ss [2, 2] [2, 9] PatternRow0Word1.color h lcert0_5 rcert0_5 ht
    · exact from_word 271881382654 j ss [2, 2] [3, 6] PatternRow0Word2.color h lcert0_6 rcert0_6 ht
    · exact from_word 271881382654 j ss [2, 3] [3, 4] PatternRow0Word3.color h lcert0_7 rcert0_7 ht
    · exact from_word 271881382654 j ss [2, 2] [2, 3, 3] PatternRow0Word0.color h lcert0_8 rcert0_8 ht
  · rcases cl with h | h | h | h | h | h | h | h | h
    · exact from_word 458722506403 j ss [8] [9] PatternRow1Word8.color h lcert1_0 rcert1_0 ht
    · exact from_word 458722506403 j ss [2] [4, 9] PatternRow1Word4.color h lcert1_1 rcert1_1 ht
    · exact from_word 458722506403 j ss [2] [6, 6] PatternRow1Word5.color h lcert1_2 rcert1_2 ht
    · exact from_word 458722506403 j ss [3] [3, 8] PatternRow1Word6.color h lcert1_3 rcert1_3 ht
    · exact from_word 458722506403 j ss [3] [4, 6] PatternRow1Word7.color h lcert1_4 rcert1_4 ht
    · exact from_word 458722506403 j ss [2, 2] [2, 9] PatternRow1Word1.color h lcert1_5 rcert1_5 ht
    · exact from_word 458722506403 j ss [2, 2] [3, 6] PatternRow1Word2.color h lcert1_6 rcert1_6 ht
    · exact from_word 458722506403 j ss [2, 3] [3, 4] PatternRow1Word3.color h lcert1_7 rcert1_7 ht
    · exact from_word 458722506403 j ss [2, 2] [2, 3, 3] PatternRow1Word0.color h lcert1_8 rcert1_8 ht
end PatternTop

open OMA.S_oeis_a117769

namespace LucasAssembly

private theorem project_amount {q m : ℕ} (f : ZMod q →+* ZMod m) (ps : List (ℕ × ℕ)) :
    f (LucasSparse.amount q ps) = LucasSparse.amount m ps := by
  have fold (xs : List (ℕ × ℕ)) :
      f (xs.map (LucasDigitBridge.foldedContribution q 30)).sum =
        (xs.map (LucasDigitBridge.foldedContribution m 30)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      simp [LucasDigitBridge.foldedContribution, map_ofNat]
  simp only [LucasSparse.amount, map_mul, map_ofNat, fold]

theorem assemble_mask
    (excluded : ∀ g t : ℕ, g ≠ 72 → t ∈ LucasFinite.targets g →
      g ∈ LucasMask.goals ∧ ∃ m : ℕ, 0 < m ∧ m ∣ 458723083203 ∧
        (LucasMaskCalc.table m g).testBit (t%m) = false)
    (valid_tables : ∀ m g : ℕ, LucasMask.valid m g (LucasMaskCalc.table m)) :
    type_of% @OMA.S_oeis_a117769.main := by
  intro k h18 hfib
  by_cases small : lucas k < 100000
  · exact A117769Lucas.small_lucas k small h18 hfib
  by_contra hz
  let n := lucas k
  let q := 458723083203
  let r := k%150000
  let x := (A117769Lucas.pair A117769Lucas.modulus r).1
  let z := x%100000
  let lo := Nat.digits 10 z
  let hi := (Nat.digits 10 n).drop 5
  let g := (Nat.digits 10 n).prod
  let v := LucasFinite.suffixProd z
  let t := (9*x+100000-9*z)%q
  have hx : n % A117769Lucas.modulus = x := A117769Lucas.lucas_mod_period k
  have hzval : n % 100000 = z := by
    dsimp [z]; rw [← hx, Nat.mod_mod_of_dvd _ (by decide : 100000 ∣ A117769Lucas.modulus)]
  have hzq : (x : ZMod q) = (n : ZMod q) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    rw [← hx, Nat.mod_mod_of_dvd _ (by decide : q ∣ A117769Lucas.modulus)]
  have hd : Nat.digits 10 n = lo ++ hi := by
    simpa only [lo,hi,← hzval,show (10:ℕ)^5 = 100000 by decide] using
      LucasDigitBridge.split_at_suffix n 5 hz
  have hlen : lo.length = 5 := by
    dsimp only [lo]; rw [← hzval]
    exact suffix_length (by dsimp [n]; omega) hz
  have hv : lo.prod = v := suffix_prod hlen
  have hvpos : 0 < v := by
    rw [← hv]; apply List.prod_pos
    intro a ha
    apply Nat.pos_of_ne_zero
    rintro rfl
    apply hz
    rw [hd]
    exact List.mem_append_left _ ha
  have hoval : Nat.ofDigits 10 lo = z := Nat.ofDigits_digits _ _
  obtain ⟨hbal, hprod, hdigits⟩ := LucasDigitBridge.decimal_sparse (M := q) (K := 30) hd hz (by decide)
  let ps := LucasDigitBridge.exceptions lo.length hi
  change g = lo.prod * (ps.map Prod.fst).prod at hprod
  rw [hv] at hprod
  have hdvd : v ∣ g := ⟨_,hprod⟩
  have hgoal : (ps.map Prod.fst).prod = g / v := by rw [hprod, Nat.mul_div_cancel_left _ hvpos]
  have htable : t ∈ LucasFinite.targets (g/v) :=
    LucasFinite.coverage r g (Nat.mod_lt _ (by decide)) (A117769Lucas.allowed_product n hz hfib) hvpos hdvd
  have hcast : (t : ZMod q) = 9*(n:ZMod q)+100000-9*(z:ZMod q) := by
    rw [show (t : ZMod q) = 9*(x:ZMod q) + 100000 - 9*(z:ZMod q) from target_cast (Nat.mod_le _ _), hzq]
  have hbase : (10:ZMod q)^(lo.length % 30) = 100000 := by rw [hlen]; decide
  rw [hoval, hbase] at hbal
  have ht : (t:ZMod q) = 10^((lo.length+hi.length)%30) + LucasSparse.amount q ps := by
    dsimp only [LucasSparse.amount, ps]
    rw [hcast, hbal]
    ring
  by_cases is72 : g/v=72
  · rw [is72] at hgoal htable
    have two : t=271881382654 ∨ t=458722506403 := by simpa [LucasFinite.targets] using htable
    exact PatternTop.no72 two ps hgoal hdigits ht
  obtain ⟨hlisted,m,hm,hmq,hmiss⟩ := excluded _ _ is72 htable
  let f : ZMod q →+* ZMod m := ZMod.castHom hmq (ZMod m)
  have projected := congrArg f ht
  simp only [map_natCast, map_add, map_pow, map_ofNat, project_amount] at projected
  have hit := LucasMask.hit_of_sparse hm (valid_tables m (g/v)) ps hlisted
    (dvd_refl (g/v)) hgoal hdigits projected
  rw [hmiss] at hit
  contradiction

end LucasAssembly

theorem OMA.solution : type_of% @OMA.S_oeis_a117769.main :=
  LucasAssembly.assemble_mask LucasMaskRows.witnessed_small LucasMaskCalc.all_tables
