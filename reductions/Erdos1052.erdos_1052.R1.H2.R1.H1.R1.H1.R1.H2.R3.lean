import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Tree.Basic

/-! A reduction of the single-repeated-prime case of Erdős 1052.
For large a, exponent eleven forces 5, 11, and at least one of 23 and 31.
If neither 23 nor 31 divides n, the exponent is thirteen and all five primes
11, 43, 47, 53, and 71 divide n. If a is even, exactly one prime divisor of
2^a+1 is 2 modulo 3. When a is 8 modulo 16, that prime is 257. The simple odd primes of n
outside the eight listed residue-two primes contain exactly one more in this class.

The forced factor chains for the exponents are from the ancestor reductions.
The third case of PR 43224 motivated the special seed calculation.
The general window and path estimates adapt the work identified below.
The two uniform upper bounds remain open. -/

/- Graham path bounds and finite certificates for a stripped unitary-divisor identity.
The path and window arguments adapt the proof in PR 35099 of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2. -/

namespace OMA.WeightCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem certificate {P : Finset ℕ} {m num den lim : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (ctx_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ctx_E : (2 ^ m + 1) * num * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * den * ∏ p ∈ P, p)
    (ctx_s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (ctx_s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (ctx_s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (ctx_led : ¬ 3 ^ (lim+1) ∣ ∏ p ∈ P, (p + 1))
    (ctx_hm : 262 ≤ m) :
    let subProds (l : List ℕ) : List ℕ :=
      l.foldr (fun c r => r ++ r.map (fun d => c*d)) [1]
    let opens (X : List ℕ) := X.filter (fun c => X.all (fun x => (x+1)%c != 0))
    let succProd (X : List ℕ) := (X.map (fun x => x+1)).prod
    let candOk (X Y F : List ℕ) (N' v : ℕ) :=
      decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
        F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)
    let winOk (X Y F : List ℕ) (N N' : ℕ) :=
      decide (N' < 2*N) && (subProds (opens X)).all (fun d => (List.range (lim+1)).all (fun j =>
        (3^j*succProd X) % (3^(lim+1)) == 0 || decide (N < 3^j*d) ||
          candOk X Y F N' (2^(Nat.log2 (N/(3^j*d))+1)*(3^j*d)-1)))
    let upOk (X : List ℕ) := decide (2*den*X.prod ≤ num*succProd X)
    let ledgerLeft (X : List ℕ) := Nat.findGreatest (fun j => ¬ 3^(lim+1) ∣ 3^j*succProd X) lim
    let lowOk (X : List ℕ) (N : ℕ) :=
      decide (5 ≤ N) && decide ((2^262+1)*num*succProd X*(N+1)^((opens X).length+ledgerLeft X+1) <
        2*2^262*den*X.prod*(N-1)^((opens X).length+ledgerLeft X)*(N-3))
    let chk (t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) : List ℕ → List ℕ → ℕ → Bool :=
      BinaryTree.rec (motive := fun _ => List ℕ → List ℕ → ℕ → Bool)
        (fun X _ N => lowOk X N)
        (fun tag _ _ left right X Y N => match tag with
          | .inl (N',F) => winOk X Y F N N' && left X Y N'
          | .inr none => upOk X
          | .inr (some y) => decide (y ∉ X) && left (y::X) Y N && right X (y::Y) N) t
    ∀ t X Y N, chk t X Y N = true →
      (∀ x ∈ X, x ∈ P) → X.Nodup → (∀ y ∈ Y, y ∉ P) →
      (∀ p ∈ P, p < N → p ∈ X) → False := by
  intro subProds opens succProd candOk winOk upOk ledgerLeft lowOk chk
  let St (p : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ p) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ p) ∧ ∀ q ∈ p, q < N → q ∈ X
  have hdenq : (0 : ℚ) < den := by exact_mod_cast hden
  have hnumq : (0 : ℚ) < num := by exact_mod_cast hnum
  have incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
      St P (y :: X) Y N := by
    obtain ⟨hXP, hXn, hY, hcl⟩ := h
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hXP x hx

  have excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
    obtain ⟨hXP, hXn, hY, hcl⟩ := h
    refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hY x hx

  have mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
 := by
    intro l
    induction l with
    | nil =>
      intro _ d hd
      rw [List.prod_nil, Nat.dvd_one] at hd
      rw [hd]
      exact List.mem_singleton.mpr rfl
    | cons c t ih =>
      intro hl d hd
      have hc : c.Prime := hl c List.mem_cons_self
      have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [List.prod_cons] at hd
      change d ∈ subProds t ++ (subProds t).map (fun z => c*z)
      rw [List.mem_append, List.mem_map]
      by_cases hcd : c ∣ d
      · obtain ⟨d', rfl⟩ := hcd
        exact Or.inr ⟨d', ih ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
      · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
        rw [mul_comm] at hd
        exact Or.inl (ih ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

  have dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
      (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
    rcases k with _ | _ | k
    · rw [pow_zero]
      exact one_dvd _
    · rw [zero_add, pow_one] at hck ⊢
      exact h c hc hck
    · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

  have mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
      (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
    refine List.mem_filter.mpr ⟨hc, ?_⟩
    simp only [bne_iff_ne, ne_eq, List.all_eq_true]
    exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

  have succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
    List.prod_toFinset _ hn

  have prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
    rw [List.prod_toFinset _ hn, List.map_id']

  have prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
      {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
      (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
    have hdisj : Disjoint T X.toFinset :=
      Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
    rw [← succProd_eq hn, ← Finset.prod_union hdisj]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

  have pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
      2 ^ (Nat.log2 (N / w) + 1) * w = t := by
    have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
    have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
      (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
    have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
    have hgt : Nat.log2 (N / w) < i := by
      by_contra hle
      have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
      omega
    have hlt : i < Nat.log2 (N / w) + 2 := by
      by_contra hge
      have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
      have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
      omega
    have hi : i = Nat.log2 (N / w) + 1 := by omega
    rw [ht, hi]

  have extend  {X Y F : List ℕ} {N N' : ℕ}
      (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
    obtain ⟨hXP, hXn, hY, hcl⟩ := h
    refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
    by_cases hpN : p < N
    · exact hcl p hp hpN
    by_contra hpX
    simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨hN2, hall⟩ := hchk
    have hpp := (ctx_hP p hp).1
    have hp2 := (ctx_hP p hp).2
    have hpodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | h2
      · exact absurd h2 hp2
      · exact h2
    obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hiu
      omega
    obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
    have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
    have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
      ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
    have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
      obtain ⟨hc2, hcz⟩ := hprime c hc hcd
      have hcp : c ∣ p + 1 := hcd.trans hdvd
      have hcP : c ∈ P := ctx_s1 c hc hc2 hcz p hp hcp
      have h2c := two_mul_le hc hc2 hpp hp2 hcp
      have hcX : c ∈ X := hcl c hcP (by omega)
      refine mem_opens hcX fun x hx hcx => ?_
      exact hpX ((ctx_s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
    have hdD : d ∣ (opens X).prod := dvd_of_primes
      (fun c hc hcc => by
        obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
        exact ctx_s6 c hc hc2 hcz p hp (hcc.trans hdvd))
      (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
    have hmem : d ∈ subProds (opens X) := mem_subProds _
      (fun c hc => (ctx_hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
    have hjL : j < (lim+1) := by
      by_contra hj
      exact ctx_led (((pow_dvd_pow 3 (by omega : lim+1 ≤ j)).trans hjdvd).trans
        (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
    have hi1 : 1 ≤ i := by
      by_contra hi
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero, one_mul] at hiu
      exact hu ⟨(p + 1) / 2, by omega⟩
    have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
    have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
    have hwN : 3 ^ j * d ≤ N := by
      by_contra hNw
      have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
      omega
    have h1 := hall d hmem j (List.mem_range.mpr hjL)
    rw [Bool.or_eq_true, Bool.or_eq_true] at h1
    rcases h1 with (h1 | h1) | h1
    · have h2 : 3 ^ (lim+1) ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
      have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
      have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
      rw [Finset.prod_singleton] at h4
      exact ctx_led (h2.trans (h3.trans h4))
    · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
    · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
        rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
      rw [hv] at h1
      simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
      · omega
      · exact hpX h1
      · exact hY p h1 hp
      · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

  have up_kill  {X Y : List ℕ} {N : ℕ}
      (h : St P X Y N) (hchk : upOk X = true) : False := by
    obtain ⟨hXP, hXn, -, -⟩ := h
    simp only [upOk, decide_eq_true_eq] at hchk
    have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
    have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
    have h2 := Finset.prod_sdiff hF (f := fun p => p)
    rw [succProd_eq hXn] at h1
    rw [prod_eq hXn] at h2
    have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
      Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
    have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
    have hSpos : 0 < succProd X := by
      unfold succProd
      exact List.prod_pos (fun a ha => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        exact Nat.succ_pos x)
    have E := ctx_E
    rw [← h1, ← h2] at E
    have key : 2 ^ (m + 1) * den * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
        (2 ^ m + 1) * num * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
      calc 2 ^ (m + 1) * den * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
          = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * den * X.prod)) := by ring
        _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (num * succProd X)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
        _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (num * succProd X)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos hnum hSpos))
        _ = (2 ^ m + 1) * num * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
    exact absurd E.symm (Nat.ne_of_lt key)

  have balance_q  :
      (1 + 1 / (2 : ℚ) ^ m) * ((num : ℚ) / (den : ℚ)) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hpos : ∀ p ∈ P, 0 < p := fun p hp => (ctx_hP p hp).1.pos
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * num * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * den * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) ctx_E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith

  have weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
      (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
 := by
    intro X
    induction X with
    | nil => intro _; simp [succProd]
    | cons x t ih0 =>
      intro h
      have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
      have ht : (0 : ℚ) < (t.prod : ℚ) := by
        exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have ih := ih0 (fun a ha => h a (List.mem_cons_of_mem _ ha))
      unfold succProd at ih ⊢
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
      push_cast
      field_simp

  have final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
      (h : (2 ^ 262 + 1) * num * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 262 * den * Pi * (N - 1) ^ E * (N - 3)) :
      (1 + 1 / (2 : ℚ) ^ 262) * ((num : ℚ) / (den : ℚ)) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e3 : k + 3 - 3 = k := by omega
    rw [e1, e3] at h
    have hq := (Nat.cast_lt (α := ℚ)).mpr h
    push_cast at hq
    have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
    have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
    have e : (1 + 1 / (2 : ℚ) ^ 262) * ((num : ℚ) / (den : ℚ)) * ((S : ℚ) / Pi) *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
        (((2 : ℚ) ^ 262 + 1) * num * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
          (2 ^ 262 * den * Pi * ((k : ℚ) + 2) ^ E * k) := by
      push_cast
      have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
      have e5 : (k : ℚ) + 3 - 3 = k := by ring
      rw [e4, e5, div_pow]
      field_simp
      ring
    rw [e, div_lt_iff₀ (by positivity)]
    linarith

  have low_kill  {X Y : List ℕ} {N : ℕ}
      (h : St P X Y N) (hchk : lowOk X N = true) : False := by
    obtain ⟨hXP, hXn, -, hcl⟩ := h
    simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hN5, hnum⟩ := hchk
    classical
    obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
    have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
    have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
    have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
    have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
      by_contra hlt
      exact hQX q hq (hcl q (hQP q hq) (by omega))
    have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
      fun p hp h1 => by
        obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
        exact ⟨hc, hc2, hnz hcN, ctx_s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
          two_mul_le hc hc2 (ctx_hP p hp).1 (ctx_hP p hp).2 (hg p).1⟩
    have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
      fun q _ hgq h1 => by
        have := (ctx_hP _ (hQP _ hgq)).1
        rw [h1] at this
        exact Nat.not_prime_one this
    have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
      (P.filter (fun p => p ∉ X)) rfl
      (fun q hq => (ctx_hP q (hQP q hq)).1.pos)
      (fun q hq hgq => by
        obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        have := hc.two_le
        omega)
      (fun q hq q' hq' hgq he => by
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact ctx_s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
      (fun q hq => one_add_le_B (ctx_hP q (hQP q hq)).1.two_le)
      (fun q hq hgq => by
        obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact B_step hc.two_le h2)
    generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
    have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq
      exact (Finset.mem_filter.mp hq).1
    have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq
      exact (Finset.mem_filter.mp hq).2
    have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
    have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
      have hqP := hRP q hq
      obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
      have hcX : g q ∈ X := by
        by_contra hcX
        exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
      refine mem_opens hcX
        fun x hx hcx => ?_
      exact hQX q (hRQ q hq) ((ctx_s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
    have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
      B_anti (by omega) (hQN q (hRQ q hq))
    have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
      B_nonneg (ctx_hP q (hRP q hq)).1.pos
    have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
      refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
      · intro q hq
        obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
      · intro q hq q' hq' he
        obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
        exact ctx_s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hledB : ¬ 3 ^ (lim+1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
      fun hd => by
        have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
          (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
        have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
            ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
          rw [← Finset.prod_const]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
        exact ctx_led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
    have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
      apply Nat.le_findGreatest _ hledB
      by_contra hgt
      apply hledB
      exact (pow_dvd_pow 3 (by omega : lim+1 ≤ _)).trans (dvd_mul_right _ _)
    have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
      fun q hq => by
        obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
        refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
        have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
        rw [Finset.mem_singleton] at this
        exact hzq (this ▸ hcd)
    have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega)
        (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := hpow q hq
      obtain ⟨k', hk'⟩ := hpow q' hq'
      have hkk : k < k' := by
        by_contra hge
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
      rw [pow_succ] at this
      omega
    have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
    have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
      exact div_nonneg (by linarith) (by linarith)
    have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
    have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
      rw [← hsplit1, ← hsplit2, ← mul_assoc]
      refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
        (pow_nonneg hB0 _)
      · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (ctx_hP x (hXP x hx)).1.pos
    have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
      ext x
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
    have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
    rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
    have hbal := balance_q
    rw [← hsplitP] at hbal
    have hPipos : 0 < X.prod := List.prod_pos hXpos
    have hfin := final_ineq hN5 hPipos hnum
    have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 262 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ctx_hm)
    have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hQle := hpath.trans hRbound
    have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((num : ℚ) / (den : ℚ)) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
        (1 + 1 / (2 : ℚ) ^ 262) * ((num : ℚ) / (den : ℚ)) * ((succProd X : ℚ) / (X.prod : ℚ)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
      have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((num : ℚ) / (den : ℚ)) ≤ (1 + 1 / (2 : ℚ) ^ 262) * ((num : ℚ) / (den : ℚ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
          (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
      calc (1 + 1 / (2 : ℚ) ^ m) * ((num : ℚ) / (den : ℚ)) *
          ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
          ≤ (1 + 1 / (2 : ℚ) ^ 262) * ((num : ℚ) / (den : ℚ)) * ((succProd X : ℚ) / (X.prod : ℚ) *
            ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
              (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
            mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
        _ = _ := by ring
    linarith

  have sound : ∀ (t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) X Y N,
      chk t X Y N = true → St P X Y N → False := by
    intro t
    induction t with
    | nil =>
      intro X Y N h hs
      exact low_kill hs h
    | node tag l r il ir =>
      intro X Y N h hs
      rcases tag with ⟨n,f⟩ | v
      · change (winOk X Y f N n && chk l X Y n) = true at h
        rw [Bool.and_eq_true] at h
        exact il X Y n h.2 (extend hs h.1)
      · cases v with
        | none => exact up_kill hs h
        | some y =>
          change ((decide (y ∉ X) && chk l (y::X) Y N) && chk r X (y::Y) N) = true at h
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          by_cases hy : y ∈ P
          · exact il _ _ _ h.1.2 (incl hs hy h.1.1)
          · exact ir _ _ _ h.2 (excl hs hy)
  intro t X Y N h hX hnd hY hN
  exact sound t X Y N h ⟨hX,hnd,hY,hN⟩

end OMA.WeightCertificates

namespace OMA.WeightCertificates
-- e11_no5 uses 3 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e11_no5 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*8192*∏ p ∈ P, (p+1) = 2^(m+1)*6561*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(8+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([7,17,67,83,331,661,5] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 5 → p ∈ ([] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 8) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 5 → p ∈ X) : ∀ p ∈ P, p < 5 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h11 : 11 ∈ P
  ·
    by_cases h23 : 23 ∈ P
    ·
      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
        (w 9 [] (w 17 [3] (w 31 [3] (b 31 (w 43 [5] (b 43 (w 47 [3] (b 47 (w 53 [] (b 53 (w 61 [] (b 61 (w 71 [3] (b 71
        (w 127 [3,5,7,11] l) (w 127 [3,5,7,11] l))) (w 71 [3] (b 71 l (w 127 [3,5,7] l))))) (w 61 [] (b 61 (w 71 [3] (b
        71 (w 107 [3,5,7] l) (w 107 [3,5,7] l))) (w 71 [3] (b 71 (w 107 [3,5,7] l) (w 107 [3,5,7] l))))))) (w 53 [] (b
        53 (w 61 [] (b 61 (w 71 [3] (b 71 l (w 107 [3,5,7] l))) (w 71 [3] l))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 107
        [5,7] l) (w 107 [5,7] l))) (w 71 [3] (b 71 (w 107 [5,7] l) (w 107 [5,7] l))))))))) (w 47 [3] (b 47 (w 53 [] (b
        53 (w 61 [] (b 61 (w 71 [3,5] (b 71 l (w 127 [3,5,7,11] l))) (w 71 [3,5] l))) (w 61 [] (b 61 (w 71 [3,5] (b 71
        (w 107 [3,5,7] l) (w 107 [3,5,7] l))) (w 71 [3,5] (b 71 (w 107 [3,5,7] l) (w 107 [3,5,7] l))))))) (w 53 [] (b 53
        (w 61 [] (b 61 (w 71 [3,5] l) (w 71 [3,5] l))) (w 61 [] (b 61 (w 71 [3,5] (b 71 (w 107 [3,5,7] l) (w 107 [3,5,7]
        l))) (w 71 [3,5] (b 71 l (w 107 [3,5,7] l))))))))))) (w 43 [5] (b 43 (w 47 [3] (b 47 (w 53 [] (b 53 (w 71 [3] l)
        (w 71 [3] l))) (w 53 [] (b 53 (w 71 [3] l) (w 71 [3] l))))) (w 47 [3] (b 47 (w 53 [] (b 53 (w 71 [3,5] l) (w 71
        [3,5] l))) (w 53 [] (b 53 l (w 71 [3,5] l)))))))))))
      exact run t [23,11] [7,17,67,83,331,661,5] 5 (by decide +kernel)
        (keepPresent h23 (keepPresent h11 hX)) (by decide) hY (more (y := 23) (more (y := 11) hN))
    ·
      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
        (w 9 [] (w 17 [3] (w 31 [3] (b 31 (w 43 [5] (b 43 (w 47 [] (b 47 (w 53 [] (b 53 (w 61 [] (b 61 (w 71 [3] l) (w
        71 [3] l))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))) (w 71 [3] (b 71 l (w 107 [3,5]
        l))))))) (w 53 [] (b 53 (w 61 [] l) (w 61 [] (b 61 (w 71 [3] l) (w 71 [3] l))))))) (w 47 [] (b 47 (w 53 [] (b 53
        (w 61 [] l) (w 61 [] (b 61 (w 71 [3,5] l) (w 71 [3,5] l))))) (w 53 [] (b 53 (w 61 [] l) (w 61 [] (b 61 (w 71
        [3,5] l) (w 71 [3,5] l))))))))) (w 43 [5] (b 43 (w 47 [] (b 47 (w 53 [] (b 53 l (w 71 [3] l))) (w 53 [] (b 53 l
        (w 71 [3] l))))) (w 47 [] (b 47 (w 53 [] (b 53 l (w 71 [3,5] l))) (w 53 [] l)))))))))
      exact run t [11] [23,7,17,67,83,331,661,5] 5 (by decide +kernel)
        (keepPresent h11 hX) (by decide) (keepAbsent h23 hY) (more (y := 11) hN)
  ·
    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
      (w 9 [] (w 17 [3] (w 23 [] (b 23 (w 31 [] (b 31 (w 47 [3,5] (b 47 (w 53 [] (b 53 l (w 61 [] l))) (w 53 [] (b 53
      l (w 61 [] l))))) (w 47 [3,5] l))) (w 31 [] (b 31 (w 47 [5] (b 47 (w 53 [] l) (w 53 [] l))) (w 47 [5] l)))))))
    exact run t [] [11,7,17,67,83,331,661,5] 5 (by decide +kernel)
      hX (by decide) (keepAbsent h11 hY) hN

-- e11_no11 uses 47 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e11_no11 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*8192*∏ p ∈ P, (p+1) = 2^(m+1)*6561*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(8+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([5] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([7,17,67,83,331,661,11] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 7 → p ∈ ([5] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 8) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 7 → p ∈ X) : ∀ p ∈ P, p < 7 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h19 : 19 ∈ P
  ·
    by_cases h23 : 23 ∈ P
    ·
      by_cases h31 : 31 ∈ P
      ·
        by_cases h37 : 37 ∈ P
        ·
          by_cases h47 : 47 ∈ P
          ·
            by_cases h53 : 53 ∈ P
            ·
              by_cases h61 : 61 ∈ P
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3] (w 73 [3] (b 73 (w 127 [3,7,11] (b 127 (w 211 [3,5,11] (b 211 (w 283 [3,11] (b 283
                    (w 367 [3] (b 367 (w 421 [3] (b 421 (w 487 [] (b 487 (w 733 [3,5,7,11] l) (w 733 [3,5,7,11] l))) (w 487 [] (b
                    487 (w 733 [3,5,7,11] l) (w 733 [3,5,7,11] l))))) (w 421 [3] (b 421 (w 487 [] (b 487 (w 751 [3,5,7,11] l) (w 751
                    [3,5,7,11] l))) (w 487 [] (b 487 (w 751 [3,5,7,11] l) (w 751 [3,5,7,11] l))))))) (w 367 [3] (b 367 (w 421 [3] (b
                    421 (w 487 [] (b 487 (w 733 [3,7,11] l) (w 733 [3,7,11] l))) (w 487 [] l))) (w 421 [3] (b 421 (w 487 [] l) (w
                    487 [] l))))))) (w 283 [3,11] (b 283 (w 367 [3] (b 367 (w 487 [3] l) (w 487 [3] l))) (w 367 [3] (b 367 (w 487
                    [3] l) (w 487 [3] l))))))) (w 211 [3,5,11] (b 211 (w 283 [3] (b 283 (w 367 [3] l) (w 367 [3] l))) (w 283 [3] (b
                    283 (w 367 [3] l) (w 367 [3] l))))))) (w 127 [3,7,11] (b 127 (w 211 [3,11] (b 211 (w 283 [3,11] (b 283 (w 367
                    [5] l) (w 367 [5] l))) (w 283 [3,11] (b 283 (w 367 [5] l) (w 367 [5] l))))) (w 211 [3,11] (b 211 (w 283 [3] l)
                    (w 283 [3] l))))))))))
                  exact run t [71,61,53,47,37,31,23,19,5] [7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h61 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))))) (by decide) hY (more (y := 71) (more (y := 61) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))))
                ·
                  by_cases h73 : 73 ∈ P
                  ·
                    by_cases h127 : 127 ∈ P
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 137 [3,11] (b 137 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 421
                        [3,11] (b 421 (w 487 [] l) (w 487 [] l))) (w 421 [3,11] l))) (w 211 [] (b 211 (w 281 [3,11] (b 281 (w 421 [3] l)
                        (w 383 [3,5] l))) (w 281 [3,11] (b 281 (w 487 [3] l) (w 317 [3] (b 317 (w 487 [3] l) (w 383 [3,5] l))))))))) (w
                        191 [3,5,11] (b 191 (w 211 [] (b 211 (w 281 [3,5,11] (b 281 (w 367 [3] (b 367 (w 421 [3] l) (w 421 [3] l))) (w
                        367 [3,5] (b 367 (w 383 [3] (b 383 (w 421 [] (b 421 (w 487 [] l) (w 487 [] l))) (w 421 [] (b 421 (w 487 [19] l)
                        (w 487 [19] l))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 487 [] l) (w 487 [] l))) (w 421 [] l))))))) (w 281
                        [3,5,11] (b 281 (w 367 [3] l) (w 317 [3] (b 317 (w 367 [] l) (w 367 [5] (b 367 (w 383 [3] (b 383 (w 487 [3] l)
                        (w 487 [3,19] l))) (w 383 [3] l))))))))) (w 211 [] (b 211 (w 281 [3,5,11] (b 281 (w 367 [3,5] l) (w 367 [3,5,7]
                        (b 367 (w 383 [3] (b 383 (w 421 [] l) (w 421 [] l))) (w 383 [3] l))))) (w 281 [3,5,11] (b 281 (w 317 [3] (b 317
                        l (w 367 [5] l))) (w 317 [3,7] (b 317 (w 367 [5] l) (w 367 [5] l)))))))))))))))
                      exact run t [127,73,61,53,47,37,31,23,19,5] [71,7,17,67,83,331,661,11] 7 (by decide +kernel)
                        (keepPresent h127 (keepPresent h73 (keepPresent h61 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))))) (by decide) (keepAbsent h71 hY) (more (y := 127) (more (y := 73) (more (y := 61) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))))
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 137 [3,11] (b 137 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 421
                        [3] l) (w 421 [3] l))) (w 211 [] (b 211 (w 281 [3] (b 281 l (w 383 [3,5] l))) (w 281 [3] l))))) (w 191 [3,5,11]
                        (b 191 (w 211 [] (b 211 (w 281 [3,5] (b 281 (w 367 [3] l) (w 367 [3,5] l))) (w 281 [3,5] (b 281 l (w 317 [3]
                        l))))) (w 211 [] (b 211 (w 281 [3,5] (b 281 l (w 367 [3,5,7] l))) (w 281 [3,5] l)))))))))))
                      exact run t [73,61,53,47,37,31,23,19,5] [127,71,7,17,67,83,331,661,11] 7 (by decide +kernel)
                        (keepPresent h73 (keepPresent h61 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))))) (by decide) (keepAbsent h127 (keepAbsent h71 hY)) (more (y := 73) (more (y := 61) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 127 [3,11] (b 127 (w 137 [] (b 137 (w 191 [3,11] (b 191 (w 211
                      [] (b 211 (w 421 [3,5,11] l) (w 421 [3,5,11] l))) (w 211 [] (b 211 (w 281 [3,11,13] (b 281 l (w 383 [3,5] l)))
                      (w 281 [3,11,13] l))))) (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 281 [3,5,11,13] (b 281 (w 367 [5] l) (w 367 [5]
                      l))) (w 281 [3,5,11,13] (b 281 (w 367 [5] l) (w 317 [5] l))))) (w 211 [] (b 211 (w 281 [3,5,11,13] (b 281 l (w
                      367 [5,7] l))) (w 281 [3,5,11,13] l))))))) (w 137 [] (b 137 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 421 [3,5]
                      l) (w 421 [3,5] l))) (w 211 [] (b 211 (w 281 [3,13] l) (w 281 [3,13] l))))) (w 191 [3,11] (b 191 (w 211 [] (b
                      211 (w 281 [3,5,13] l) (w 281 [3,5,13] l))) (w 211 [] (b 211 (w 281 [3,5,13] l) (w 281 [3,5,13] l)))))))))))))
                    exact run t [61,53,47,37,31,23,19,5] [73,71,7,17,67,83,331,661,11] 7 (by decide +kernel)
                      (keepPresent h61 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))) (by decide) (keepAbsent h73 (keepAbsent h71 hY)) (more (y := 61) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3] (w 73 [3] (b 73 (w 127 [3,7] (b 127 (w 211 [3,5,11] (b 211 (w 283 [3,11,13] (b 283
                    (w 367 [3] l) (w 367 [3] l))) (w 283 [3,11,13] (b 283 (w 367 [3] l) (w 367 [3] l))))) (w 211 [3,5,11] (b 211 (w
                    283 [3,13] l) (w 283 [3,13] l))))) (w 127 [3,7] (b 127 (w 211 [3,11] (b 211 (w 283 [3,11,13] l) (w 283 [3,11,13]
                    l))) (w 211 [3,11] l))))))))
                  exact run t [71,53,47,37,31,23,19,5] [61,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))) (by decide) (keepAbsent h61 hY) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 127 [3,5,7] (b 127 (w 137 [] (b 137 (w 191 [5,11] (b 191 (w
                    211 [] (b 211 (w 421 [3,11,13] l) (w 421 [3,11,13] l))) (w 211 [] (b 211 (w 281 [3,11,13] (b 281 l (w 383 [3,7]
                    l))) (w 281 [3,11,13] l))))) (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 281 [3,5,11,13] (b 281 (w 367 [3] l) (w
                    367 [3] l))) (w 281 [3,5,11,13] (b 281 l (w 317 [3] l))))) (w 211 [] (b 211 (w 281 [3,5,11,13] (b 281 l (w 367
                    [3,7] l))) (w 281 [3,5,11,13] l))))))) (w 137 [] (b 137 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 421 [3,13] l)
                    (w 421 [3,13] l))) (w 211 [] (b 211 (w 281 [3,13] l) (w 281 [3,13] l))))) (w 191 [3,5,11] (b 191 (w 211 [] (b
                    211 (w 281 [3,5,13] l) (w 281 [3,5,13] l))) (w 211 [] (b 211 (w 281 [3,5,13] l) (w 281 [3,5,13] l))))))))) (w
                    127 [3,5,7] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 421 [3,5,11,13] l) (w 421
                    [3,5,11,13] l))) (w 211 [] (b 211 (w 281 [3,11,13] l) (w 281 [3,11,13] l))))) (w 191 [3,5,11] (b 191 (w 211 []
                    (b 211 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))) (w 211 [] (b 211 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13]
                    l))))))) (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))))))))
                  exact run t [53,47,37,31,23,19,5] [71,61,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h71 (keepAbsent h61 hY)) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
            ·
              by_cases h61 : 61 ∈ P
              ·
                by_cases h71 : 71 ∈ P
                ·
                  by_cases h73 : 73 ∈ P
                  ·
                    by_cases h107 : 107 ∈ P
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 13 [] (w 25 [3] (w 49 [3] (w 97 [3,7] (w 127 [11] (b 127 (w 253 [3,5,11] (w 283 [3,11] (b 283 (w 367 [3] l)
                        (w 367 [3] l)))) (w 253 [3,5,11] (w 283 [3] l))))))))
                      exact run t [107,73,71,61,47,37,31,23,19,5] [53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                        (keepPresent h107 (keepPresent h73 (keepPresent h71 (keepPresent h61 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))))) (by decide) (keepAbsent h53 hY) (more (y := 107) (more (y := 73) (more (y := 71) (more (y := 61) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))))
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 281
                        [3,11] (b 281 (w 283 [] (b 283 (w 487 [3] l) (w 487 [3] l))) (w 283 [] (b 283 (w 383 [3,5] (b 383 (w 487 [] l)
                        (w 487 [19] l))) (w 383 [3,5] (b 383 (w 487 [] l) (w 487 [5,19] l))))))) (w 281 [3,11] (b 281 (w 283 [] (b 283
                        (w 383 [3,5] l) (w 383 [3,5] l))) (w 283 [] (b 283 (w 383 [3,5,7] l) (w 383 [3,5,7] l))))))) (w 191 [3,5,11] (b
                        191 (w 281 [3,5,11] (b 281 (w 283 [] (b 283 (w 367 [3,5] (b 367 (w 383 [3] (b 383 (w 487 [] l) (w 487 [19] l)))
                        (w 383 [3] (b 383 (w 487 [] l) (w 487 [19] l))))) (w 367 [3,5] l))) (w 283 [] (b 283 (w 367 [3,5,7] (b 367 (w
                        383 [3] (b 383 (w 487 [19] l) (w 487 [19] l))) (w 383 [3] (b 383 (w 487 [19] l) (w 487 [7,19] l))))) (w 367
                        [3,5,7] (b 367 (w 383 [3] (b 383 (w 487 [5,19] l) (w 487 [5,19] l))) (w 383 [3] l))))))) (w 281 [3,5,11] (b 281
                        (w 283 [] (b 283 (w 367 [3,5,7] l) (w 367 [3,5,7] l))) (w 283 [] (b 283 (w 367 [3,5,7] l) (w 367 [3,5,7]
                        l))))))))) (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 281 [3] (b 281 (w 283 [] (b 283 (w 487 [3] l) (w 487 [3]
                        l))) (w 283 [] (b 283 (w 383 [3,5] l) (w 383 [3,5] l))))) (w 281 [3] l))) (w 191 [3,5,11] (b 191 (w 281 [3,5] (b
                        281 (w 283 [] (b 283 (w 367 [3,5] l) (w 367 [3,5] l))) (w 283 [] (b 283 (w 367 [3,5,7] l) (w 367 [3,5,7] l)))))
                        (w 281 [3,5] l)))))))))))
                      exact run t [73,71,61,47,37,31,23,19,5] [107,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                        (keepPresent h73 (keepPresent h71 (keepPresent h61 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))))) (by decide) (keepAbsent h107 (keepAbsent h53 hY)) (more (y := 73) (more (y := 71) (more (y := 61) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 107 [] (b 107 (w 127 [11] (b 127 (w 253 [3,11] (w 283 [3,11] l))
                      (w 253 [3,11] l))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,11] (b 191 (w 281 [3,11,13] (b 281 (w 283 [] (b
                      283 (w 487 [3,5] l) (w 487 [3,5] l))) (w 283 [] (b 283 (w 383 [3,5] l) (w 383 [3,5] l))))) (w 281 [3,11,13] (b
                      281 l (w 283 [] (b 283 (w 383 [3,5,7] l) (w 383 [3,5,7] l))))))) (w 191 [3,11] (b 191 (w 281 [3,5,11,13] (b 281
                      (w 283 [] (b 283 (w 367 [5] l) (w 367 [5] l))) (w 283 [] (b 283 (w 367 [5,7] l) (w 367 [5,7] l))))) (w 281
                      [3,5,11,13] (b 281 l (w 283 [] (b 283 (w 367 [5,7] l) (w 367 [5,7] l))))))))) (w 137 [] (b 137 (w 191 [3,11] (b
                      191 (w 281 [3,13] l) (w 281 [3,13] l))) (w 191 [3,11] (b 191 (w 281 [3,5,13] l) (w 281 [3,5,13] l)))))))))))))
                    exact run t [71,61,47,37,31,23,19,5] [73,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                      (keepPresent h71 (keepPresent h61 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))) (by decide) (keepAbsent h73 (keepAbsent h53 hY)) (more (y := 71) (more (y := 61) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))
                ·
                  by_cases h73 : 73 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 107 [] (b 107 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [5,11]
                      (b 191 (w 381 [3,11] l) (w 281 [3,11] (b 281 l (w 383 [3,5] l))))) (w 191 [3,5,11] (b 191 (w 281 [3,5,11] (b 281
                      (w 367 [3] l) (w 367 [3,5] l))) (w 281 [3,5,11] (b 281 l (w 367 [3,5,7] l))))))) (w 137 [] (b 137 (w 191 [5,11]
                      (b 191 (w 381 [3] l) (w 281 [3] l))) (w 191 [3,5,11] (b 191 (w 281 [3,5] l) (w 281 [3,5] l))))))) (w 127 [11] (b
                      127 (w 137 [] (b 137 (w 191 [5,7,11] (b 191 (w 281 [3,5,11] (b 281 (w 383 [3,5,7] l) (w 383 [3,5,7] l))) (w 281
                      [3,5,11] (b 281 (w 383 [3,5,7] l) (w 383 [3,5,7,17] l))))) (w 191 [3,5,7,11] (b 191 (w 281 [3,5,11] (b 281 (w
                      367 [3,5,7] l) (w 367 [3,5,7,17] l))) (w 281 [3,5,11] (b 281 (w 367 [3,5,7,17] l) (w 367 [3,5,7,17] l))))))) (w
                      137 [] (b 137 (w 191 [5,7,11] (b 191 (w 281 [3,5] l) (w 281 [3,5] l))) (w 191 [3,5,7,11] (b 191 (w 281 [3,5] l)
                      (w 281 [3,5] l)))))))))))))
                    exact run t [73,61,47,37,31,23,19,5] [71,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                      (keepPresent h73 (keepPresent h61 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))) (by decide) (keepAbsent h71 (keepAbsent h53 hY)) (more (y := 73) (more (y := 61) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 107 [] (b 107 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,11]
                      (b 191 (w 381 [3,5,11] l) (w 281 [3,11,13] l))) (w 191 [3,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13]
                      l))))) (w 137 [] (b 137 (w 191 [3,11] (b 191 (w 381 [3,5] l) (w 281 [3,13] l))) (w 191 [3,11] (b 191 (w 281
                      [3,5,13] l) (w 281 [3,5,13] l))))))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,7,11] (b 191 (w 281
                      [3,5,11,13] l) (w 281 [3,5,11,13] l))) (w 191 [3,7,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))))) (w
                      137 [] (b 137 (w 191 [3,7,11] (b 191 (w 281 [3,5,13] l) (w 281 [3,5,13] l))) (w 191 [3,7,11] (b 191 (w 281
                      [3,5,13] l) (w 281 [3,5,13] l)))))))))))))
                    exact run t [61,47,37,31,23,19,5] [73,71,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                      (keepPresent h61 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h73 (keepAbsent h71 (keepAbsent h53 hY))) (more (y := 61) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 253 [3,5,11,13] (w 283
                    [3,11] l)) (w 253 [3,5,11,13] l))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 281 [3,11,13] (b
                    281 (w 283 [] l) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 281 [3,11,13] l))) (w 191 [3,5,11] (b
                    191 (w 281 [3,5,11,13] (b 281 l (w 283 [] (b 283 (w 367 [3,7] l) (w 367 [3,7] l))))) (w 281 [3,5,11,13] l)))))
                    (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 281 [3,13] l) (w 281 [3,13] l))) (w 191 [3,5,11] (b 191 (w 281
                    [3,5,13] l) (w 281 [3,5,13] l))))))))) (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 253 [3,11,13] l) (w 253
                    [3,11,13] l))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 281 [3,11,13] l) (w 281 [3,11,13]
                    l))) (w 191 [3,5,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))))) (w 137 [] (b 137 (w 191 [3,5,11] (b
                    191 (w 281 [3,13] l) (w 281 [3,13] l))) (w 191 [3,5,11] (b 191 (w 281 [3,5,13] l) (w 281 [3,5,13]
                    l))))))))))))))
                  exact run t [71,47,37,31,23,19,5] [61,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h61 (keepAbsent h53 hY)) (more (y := 71) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191
                    [5,11] (b 191 (w 381 [3,11,13] l) (w 281 [3,11,13] l))) (w 191 [3,5,11] (b 191 (w 281 [3,5,11,13] l) (w 281
                    [3,5,11,13] l))))) (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,11] (b 191 (w 281 [3,5,13] l) (w 281 [3,5,13]
                    l))))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [5,7,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l)))
                    (w 191 [3,5,7,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))))) (w 137 [] (b 137 (w 191 [5,7,11] (b 191
                    (w 281 [3,5,13] l) (w 281 [3,5,13] l))) (w 191 [3,5,7,11] (b 191 (w 281 [3,5,13] l) (w 281 [3,5,13] l)))))))))
                    (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 381 [3,5,11,13] l) (w 281
                    [3,11,13] l))) (w 191 [3,5,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))))) (w 137 [] (b 137 (w 191
                    [3,5,11] l) (w 191 [3,5,11] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,7,11] (b 191 (w 281
                    [3,5,11,13] l) (w 281 [3,5,11,13] l))) (w 191 [3,5,7,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l)))))
                    (w 137 [] (b 137 (w 191 [3,5,7,11] l) (w 191 [3,5,7,11] l))))))))))))
                  exact run t [47,37,31,23,19,5] [71,61,53,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h71 (keepAbsent h61 (keepAbsent h53 hY))) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
          ·
            by_cases h53 : 53 ∈ P
            ·
              by_cases h61 : 61 ∈ P
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3] (w 73 [3] (b 73 (w 127 [3,5,7,11] (b 127 (w 137 [] (b 137 (w 211 [3,5] (b 211 (w
                    283 [3,11] (b 283 (w 421 [3] l) (w 421 [3] l))) (w 283 [3,11] l))) (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283
                    [3,11] (b 283 (w 367 [3] l) (w 367 [3] l))) (w 283 [3,11] (b 283 (w 367 [3] l) (w 367 [3] l))))) (w 211 [] (b
                    211 (w 283 [3,5,11] (b 283 (w 367 [3,5] l) (w 367 [3,5] l))) (w 283 [3,5,11] l))))))) (w 137 [] (b 137 (w 211
                    [3,5] l) (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283 [3] l) (w 283 [3] l))) (w 211 [] (b 211 (w 283 [3,5] l) (w
                    283 [3,5] l))))))))) (w 127 [3,5,7,11] (b 127 (w 137 [] (b 137 (w 211 [3] (b 211 (w 283 [3,11] l) (w 283 [3,11]
                    l))) (w 191 [3] (b 191 (w 211 [] (b 211 (w 283 [3,11] l) (w 283 [3,11] l))) (w 211 [] (b 211 (w 283 [3,5,11,13]
                    l) (w 283 [3,5,11,13] l))))))) (w 137 [] (b 137 (w 211 [3] l) (w 191 [3] l))))))))))
                  exact run t [71,61,53,37,31,23,19,5] [47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h61 (keepPresent h53 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))))) (by decide) (keepAbsent h47 hY) (more (y := 71) (more (y := 61) (more (y := 53) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [3,5,7] (b 107 (w 127 [11] (b 127 (w 211 [3,5] (b 211 (w
                    367 [3,11] l) (w 367 [3,11] l))) (w 211 [3,5] l))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [5,11] (b 191 (w
                    211 [] (b 211 (w 383 [3,5,11] l) (w 317 [3,11] l))) (w 211 [] (b 211 (w 383 [3,5,7,11] l) (w 317 [3,7,11] l)))))
                    (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 367 [3,5,7,11] l) (w 317 [3,5,7,11] l))) (w 211 [] (b 211 (w 367
                    [3,5,7,11] l) (w 317 [3,5,7,11] l))))))) (w 137 [] (b 137 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 383 [3,5] l)
                    (w 317 [3] l))) (w 211 [] l))) (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 367 [3,5,7] l) (w 317 [3,5,7] l))) (w
                    211 [] l))))))))) (w 107 [3,5,7] (b 107 (w 127 [11] (b 127 (w 211 [3] l) (w 211 [3] l))) (w 127 [11] (b 127 (w
                    137 [] (b 137 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 383 [3,5,11,13] l) (w 317 [3,5,11,13] l))) (w 211 [] l)))
                    (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 367 [3,5,7,11,13] l) (w 317 [3,5,7,11,13] l))) (w 211 [] (b 211 (w 367
                    [3,5,7,11,13] l) (w 317 [3,5,7,11,13] l))))))) (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] l))))))))))))
                  exact run t [61,53,37,31,23,19,5] [71,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h61 (keepPresent h53 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h71 (keepAbsent h47 hY)) (more (y := 61) (more (y := 53) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5,7] (b 127 (w 137 [] (b 137 (w 211
                  [3,5] (b 211 (w 283 [3,11,13] l) (w 283 [3,11,13] l))) (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283 [3,11,13] l)
                  (w 283 [3,11,13] l))) (w 211 [] (b 211 (w 283 [3,5,11,13] l) (w 283 [3,5,11,13] l))))))) (w 137 [] (b 137 (w 211
                  [3,5] l) (w 191 [3,5] l))))) (w 127 [3,5,7] (b 127 (w 137 [] (b 137 (w 211 [3] l) (w 191 [3,5] l))) (w 137 [] (b
                  137 (w 211 [3] l) (w 191 [3,5] l))))))) (w 73 [] (b 73 (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 211 [3,5] l)
                  (w 211 [3,5] l))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 383 [3,7,11,13] l)
                  (w 317 [3,11,13] l))) (w 211 [] l))) (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 367 [3,5,7,11,13] l) (w 317
                  [3,5,7,11,13] l))) (w 211 [] l))))) (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,11] l))))))) (w 107 [3,5,7] (b
                  107 (w 127 [3] (b 127 (w 211 [3] l) (w 211 [3] l))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191
                  [3,5,11] l))) (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))))))))))))
                exact run t [53,37,31,23,19,5] [61,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h53 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h61 (keepAbsent h47 hY)) (more (y := 53) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
            ·
              by_cases h61 : 61 ∈ P
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [5,7] (b 107 (w 127 [11] (b 127 (w 137 [] (b 137 (w 273
                    [3,5,11] l) (w 191 [3,5] (b 191 (w 283 [3,11] l) (w 283 [3,5,11] l))))) (w 137 [] (b 137 (w 273 [3,5] l) (w 191
                    [3,5] (b 191 (w 283 [3] l) (w 283 [3,5] l))))))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w
                    283 [3,11] l) (w 283 [3,5,11] l))) (w 191 [3,5,7,11] (b 191 (w 283 [3,5,11] l) (w 283 [3,5,11] l))))) (w 137 []
                    (b 137 (w 191 [3,5,11] (b 191 (w 283 [3] l) (w 283 [3,5] l))) (w 191 [3,5,7,11] (b 191 (w 283 [3,5] l) (w 283
                    [3,5] l))))))))) (w 107 [5,7] (b 107 (w 127 [11] (b 127 (w 137 [] (b 137 (w 273 [3,11] l) (w 191 [3] (b 191 (w
                    283 [3,11] l) (w 283 [3,5,11,13] l))))) (w 137 [] (b 137 (w 273 [3] l) (w 191 [3] l))))) (w 127 [11] (b 127 (w
                    137 [] (b 137 (w 191 [3,11] (b 191 (w 283 [3,11,13] l) (w 283 [3,5,11,13] l))) (w 191 [3,7,11] (b 191 (w 283
                    [3,5,11,13] l) (w 283 [3,5,11,13] l))))) (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,7,11] l))))))))))))
                  exact run t [71,61,37,31,23,19,5] [53,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h61 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h53 (keepAbsent h47 hY)) (more (y := 71) (more (y := 61) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [5,7] (b 107 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191
                    [5,11] (b 191 (w 381 [3,5,11] l) (w 381 [3,5,7,11] l))) (w 191 [3,5,11] (b 191 (w 367 [3,5,7,11] l) (w 367
                    [3,5,7,11] l))))) (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,11] l))))) (w 127 [11] (b 127 (w 137 [] (b 137
                    (w 191 [5,7,11] (b 191 (w 381 [3,5,7,11,17] l) (w 381 [3,5,7,11,17] l))) (w 191 [3,5,7,11] (b 191 (w 367
                    [3,5,7,11,17] l) (w 367 [3,5,7,11,17] l))))) (w 137 [] (b 137 (w 191 [5,7,11] (b 191 (w 381 [3,5,7,17] l) (w 381
                    [3,5,7,17] l))) (w 191 [3,5,7,11] (b 191 (w 367 [3,5,7,17] l) (w 367 [3,5,7,17] l))))))))) (w 107 [5,7] (b 107
                    (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] (b 191 (w 367 [3,5,7,11,13] l) (w 367
                    [3,5,7,11,13] l))))) (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] l))))) (w 127 [11] (b 127 (w 137 [] (b 137
                    (w 191 [3,7,11] (b 191 (w 381 [3,5,7,11,13,17] l) (w 381 [3,5,7,11,13,17] l))) (w 191 [3,7,11] (b 191 (w 367
                    [3,5,7,11,13,17] l) (w 367 [3,5,7,11,13,17] l))))) (w 137 [] (b 137 (w 191 [3,7,11] l) (w 191 [3,7,11]
                    l))))))))))))
                  exact run t [61,37,31,23,19,5] [71,53,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h61 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h47 hY))) (more (y := 61) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 273
                    [3,5,11,13] l) (w 191 [3,5] (b 191 (w 283 [3,11,13] l) (w 283 [3,5,11,13] l))))) (w 137 [] (b 137 (w 273
                    [3,5,13] l) (w 191 [3,5] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] (b 191 (w 283 [3,11,13] l) (w
                    283 [3,5,11,13] l))) (w 191 [3,5,7,11] (b 191 (w 283 [3,5,11,13] l) (w 283 [3,5,11,13] l))))) (w 137 [] (b 137
                    (w 191 [3,5,11] l) (w 191 [3,5,7,11] l))))))) (w 107 [5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 273
                    [3,11,13] l) (w 191 [3,5] l))) (w 137 [] (b 137 l (w 191 [3,5] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191
                    [3,5,11] l) (w 191 [3,5,7,11] (b 191 (w 283 [3,5,11,13] l) (w 283 [3,5,11,13] l))))) (w 137 [] (b 137 (w 191
                    [3,5,11] l) (w 191 [3,5,7,11] l))))))))))))
                  exact run t [71,37,31,23,19,5] [61,53,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h61 (keepAbsent h53 (keepAbsent h47 hY))) (more (y := 71) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 73 [3] (b 73 (w 107 [5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191
                    [5,11] l) (w 191 [3,5,11] l))) (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,11] l))))) (w 127 [3] (b 127 (w 137
                    [] (b 137 (w 191 [5,7,11] (b 191 (w 381 [3,5,7,11,13,17] l) (w 381 [3,5,7,11,13,17] l))) (w 191 [3,5,7,11] (b
                    191 (w 367 [3,5,7,11,13,17] l) (w 367 [3,5,7,11,13,17] l))))) (w 137 [] (b 137 (w 191 [5,7,11] l) (w 191
                    [3,5,7,11] l))))))) (w 107 [5,7] (b 107 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11]
                    l))) (w 137 [] (b 137 l (w 191 [3,5,11] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,7,11] l) (w 191
                    [3,5,7,11] l))) (w 137 [] (b 137 (w 191 [3,5,7,11] l) (w 191 [3,5,7,11] l))))))))))))
                  exact run t [37,31,23,19,5] [71,61,53,47,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h37 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))) (by decide) (keepAbsent h71 (keepAbsent h61 (keepAbsent h53 (keepAbsent h47 hY)))) (more (y := 37) (more (y := 31) (more (y := 23) (more (y := 19) hN))))
        ·
          by_cases h47 : 47 ∈ P
          ·
            by_cases h53 : 53 ∈ P
            ·
              by_cases h61 : 61 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 127 [3,7,11] (b 127 (w 151 [3] (b 151 (w 211 [3,11] (b 211 (w
                  283 [3,11] l) (w 283 [3,11] l))) (w 211 [3,11] (b 211 (w 283 [3,11] l) (w 283 [3,11] l))))) (w 151 [3] (b 151 (w
                  211 [3,11] l) (w 211 [3,11] l))))) (w 113 [3,5,7] (b 113 (w 127 [11] (b 127 (w 137 [] (b 137 (w 211 [11] l) (w
                  191 [3,11] (b 191 (w 211 [] (b 211 (w 367 [3,11] l) (w 367 [3,11] l))) (w 211 [] l))))) (w 137 [] (b 137 (w 211
                  [11] l) (w 191 [3,11] l))))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 151 [] (b 151 (w 191 [11] (b 191 (w 211 []
                  (b 211 (w 421 [3,7,11] l) (w 421 [3,7,11] l))) (w 211 [] l))) (w 191 [11] (b 191 (w 211 [] l) (w 211 [] l)))))
                  (w 151 [11] (b 151 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 281 [3,5,11] l) (w 281 [3,5,11] l))) (w 211 [] (b
                  211 (w 281 [3,5,11] l) (w 281 [3,5,11] l))))) (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 227 [] l) (w 227 [] l)))
                  (w 211 [] l))))))) (w 137 [] (b 137 (w 151 [] (b 151 (w 191 [11] l) (w 191 [11] l))) (w 151 [11] (b 151 (w 191
                  [3,11] l) (w 191 [3,11] l))))))))))))))
                exact run t [61,53,47,31,23,19,5] [37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h61 (keepPresent h53 (keepPresent h47 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h37 hY) (more (y := 61) (more (y := 53) (more (y := 47) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 127 [3,7] (b 127 (w 151 [3] (b 151 (w 211 [3,11] l) (w 211
                  [3,11] l))) (w 151 [3] l))) (w 113 [3,5,7] (b 113 (w 127 [3] (b 127 (w 137 [] (b 137 (w 211 [11] l) (w 191
                  [3,5,11] l))) (w 137 [] (b 137 l (w 191 [3,5,11] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 151 [] (b 151 (w
                  191 [5,11] l) (w 191 [5,11] l))) (w 151 [11] (b 151 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))) (w 137 [] (b 137
                  (w 151 [] l) (w 151 [11] l))))))))))))
                exact run t [53,47,31,23,19,5] [61,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h53 (keepPresent h47 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h61 (keepAbsent h37 hY)) (more (y := 53) (more (y := 47) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
            ·
              by_cases h61 : 61 ∈ P
              ·
                by_cases h71 : 71 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 107 [] (b 107 (w 127 [11] (b 127 (w 151 [3] (b 151 (w 283 [3,11]
                    l) (w 283 [3,11] l))) (w 151 [3] (b 151 (w 283 [3,11] l) (w 283 [3,11] l))))) (w 113 [] (b 113 (w 127 [11] (b
                    127 (w 137 [] (b 137 (w 191 [3,11] (b 191 (w 283 [3,11] l) (w 281 [3,11] l))) (w 191 [3,11] (b 191 (w 281
                    [3,5,11] l) (w 281 [3,5,11] l))))) (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] l))))) (w 127 [11] (b 127 (w
                    137 [] (b 137 (w 151 [3,11] (b 151 (w 191 [11] (b 191 (w 281 [3,11] l) (w 281 [3,11] l))) (w 191 [11] (b 191 (w
                    227 [] l) (w 227 [] l))))) (w 151 [3,11] (b 151 (w 191 [3,11] (b 191 (w 281 [3,5,11] l) (w 281 [3,5,11] l))) (w
                    191 [3,11] (b 191 (w 227 [] l) (w 227 [5] l))))))) (w 137 [] (b 137 (w 151 [3,11] (b 151 (w 191 [11] l) (w 191
                    [11] l))) (w 151 [3,11] (b 151 (w 191 [3,11] l) (w 191 [3,11] l)))))))))))))))
                  exact run t [71,61,47,31,23,19,5] [53,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h71 (keepPresent h61 (keepPresent h47 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))))) (by decide) (keepAbsent h53 (keepAbsent h37 hY)) (more (y := 71) (more (y := 61) (more (y := 47) (more (y := 31) (more (y := 23) (more (y := 19) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 13 [] (w 25 [3] (w 49 [3,5] (w 97 [3,5,7] (w 107 [] (b 107 (w 113 [] (b 113 (w 127 [11] (b 127 (w 137 [] (b
                    137 (w 273 [3,11] l) (w 191 [3,11] l))) (w 137 [] (b 137 (w 273 [3,11] l) (w 191 [3,11] l))))) (w 127 [11] (b
                    127 (w 137 [] (b 137 (w 151 [] (b 151 (w 191 [11] l) (w 191 [11] l))) (w 151 [11] (b 151 (w 191 [3,11] (b 191 (w
                    281 [3,5,11] l) (w 281 [3,5,11] l))) (w 191 [3,11] l))))) (w 137 [] (b 137 (w 151 [] l) (w 151 [11] (b 151 (w
                    191 [3,11] l) (w 191 [3,11] l))))))))) (w 113 [] (b 113 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [11] (b 191
                    (w 281 [3,11] l) (w 281 [3,5,11] l))) (w 191 [3,7,11] (b 191 (w 281 [3,5,11] l) (w 281 [3,5,11] l))))) (w 137 []
                    (b 137 (w 191 [11] l) (w 191 [3,7,11] l))))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 151 [11] (b 151 (w 191
                    [7,11] (b 191 (w 281 [3,5,11] l) (w 281 [3,5,11] l))) (w 191 [7,11] (b 191 (w 227 [5] l) (w 227 [5] l))))) (w
                    151 [11] (b 151 (w 191 [3,7,11] (b 191 (w 281 [3,5,11] l) (w 281 [3,5,11] l))) (w 191 [3,7,11] (b 191 (w 227 [5]
                    l) (w 227 [5] l))))))) (w 137 [] (b 137 (w 151 [11] (b 151 (w 191 [7,11] l) (w 191 [7,11] l))) (w 151 [11] (b
                    151 (w 191 [3,7,11] l) (w 191 [3,7,11] l)))))))))))))))
                  exact run t [61,47,31,23,19,5] [71,53,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                    (keepPresent h61 (keepPresent h47 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))))) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h37 hY))) (more (y := 61) (more (y := 47) (more (y := 31) (more (y := 23) (more (y := 19) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 107 [3,5,7] (b 107 (w 127 [3] (b 127 (w 151 [3] (b 151 (w 283
                  [3,11,13] l) (w 283 [3,11,13] l))) (w 151 [3] l))) (w 113 [] (b 113 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191
                  [3,5,11] l) (w 191 [3,5,11] l))) (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))) (w 127 [3] (b 127 (w
                  137 [] (b 137 (w 151 [3,11] (b 151 (w 191 [5,11] l) (w 191 [5,11] l))) (w 151 [3,11] (b 151 (w 191 [3,5,11] (b
                  191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))) (w 191 [3,5,11] l))))) (w 137 [] (b 137 (w 151 [3,11] l) (w
                  151 [3,11] (b 151 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))))))))) (w 107 [3,5,7] (b 107 (w 113 [] (b 113 (w 127
                  [3] (b 127 (w 137 [] (b 137 (w 273 [3,11,13] l) (w 191 [3,5,11] l))) (w 137 [] l))) (w 127 [3] (b 127 (w 137 []
                  (b 137 (w 151 [] (b 151 (w 191 [5,11] l) (w 191 [5,11] l))) (w 151 [11] (b 151 (w 191 [3,5,11] l) (w 191
                  [3,5,11] l))))) (w 137 [] l))))) (w 113 [] (b 113 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [5,11] l) (w 191
                  [3,5,7,11] l))) (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,7,11] l))))) (w 127 [3] (b 127 (w 137 [] (b 137 (w
                  151 [11] (b 151 (w 191 [5,7,11] l) (w 191 [5,7,11] l))) (w 151 [11] (b 151 (w 191 [3,5,7,11] l) (w 191
                  [3,5,7,11] l))))) (w 137 [] (b 137 (w 151 [11] l) (w 151 [11] (b 151 (w 191 [3,5,7,11] l) (w 191 [3,5,7,11]
                  l))))))))))))))))
                exact run t [47,31,23,19,5] [61,53,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h47 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))) (by decide) (keepAbsent h61 (keepAbsent h53 (keepAbsent h37 hY))) (more (y := 47) (more (y := 31) (more (y := 23) (more (y := 19) hN))))
          ·
            by_cases h53 : 53 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [] (w 25 [3] (w 49 [3,5] (w 61 [] (b 61 (w 71 [3] (b 71 (w 113 [3,5,7] (b 113 (w 127 [11] (b 127 (w 211
                [3] l) (w 211 [3] l))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 151 [3] (b 151 (w 211 [] l) (w 211 [] l))) (w 151
                [3] (b 151 (w 191 [3] l) (w 191 [3] l))))) (w 137 [] (b 137 l (w 151 [3] l))))))) (w 107 [3,5,7] (b 107 (w 127
                [11] l) (w 113 [] (b 113 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [] l) (w 191 [3,11] l))) (w 137 [] l))) (w
                127 [11] (b 127 (w 137 [] (b 137 (w 151 [11] (b 151 (w 191 [] l) (w 191 [] l))) (w 151 [11] (b 151 (w 191 [3] l)
                (w 191 [3] l))))) (w 137 [] (b 137 l (w 151 [11] l))))))))))) (w 71 [3] (b 71 (w 113 [3,5,7] (b 113 (w 127 [3]
                l) (w 127 [3] l))) (w 107 [3,5,7] (b 107 l (w 113 [] (b 113 (w 127 [3] l) (w 127 [3] l))))))))))))
              exact run t [53,31,23,19,5] [47,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h53 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))) (by decide) (keepAbsent h47 (keepAbsent h37 hY)) (more (y := 53) (more (y := 31) (more (y := 23) (more (y := 19) hN))))
            ·
              by_cases h61 : 61 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 107 [3,5,7] (b 107 (w 113 [] (b 113 (w 127 [11] l) (w 127 [11]
                  (b 127 (w 137 [] (b 137 (w 151 [3] l) (w 151 [3] (b 151 (w 191 [3] l) (w 191 [3] l))))) (w 137 [] l))))) (w 113
                  [] (b 113 (w 127 [11] (b 127 (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] l))) (w 137 [] (b 137 (w 191 [3,11]
                  l) (w 191 [3,11] l))))) (w 127 [11] (b 127 (w 137 [] (b 137 (w 151 [3,11] (b 151 (w 191 [] l) (w 191 [] l))) (w
                  151 [3,11] (b 151 (w 191 [3,7] l) (w 191 [3,7] l))))) (w 137 [] (b 137 (w 151 [3,11] l) (w 151 [3,11] l)))))))))
                  (w 107 [3,5,7] (b 107 (w 113 [] (b 113 (w 127 [11] l) (w 127 [11] (b 127 (w 137 [] (b 137 (w 151 [11] l) (w 151
                  [11] (b 151 (w 191 [3] l) (w 191 [3] l))))) (w 137 [] l))))) (w 113 [] (b 113 (w 127 [11] (b 127 (w 137 [] (b
                  137 (w 191 [7,11] l) (w 191 [3,7,11] l))) (w 137 [] (b 137 (w 191 [7,11] l) (w 191 [3,7,11] l))))) (w 127 [11]
                  (b 127 (w 137 [] (b 137 (w 151 [11] (b 151 (w 191 [7] l) (w 191 [7] l))) (w 151 [11] (b 151 (w 191 [3,7] l) (w
                  191 [3,7] l))))) (w 137 [] (b 137 (w 151 [11] l) (w 151 [11] l))))))))))))))
                exact run t [61,31,23,19,5] [53,47,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h61 (keepPresent h31 (keepPresent h23 (keepPresent h19 hX)))) (by decide) (keepAbsent h53 (keepAbsent h47 (keepAbsent h37 hY))) (more (y := 61) (more (y := 31) (more (y := 23) (more (y := 19) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 13 [] (w 25 [3] (w 49 [3,5] (w 71 [3] (b 71 (w 107 [3,5,7] (b 107 (w 113 [] (b 113 l (w 127 [3] l))) (w 113
                  [] (b 113 (w 127 [3] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 137 [] l))) (w 127 [3]
                  (b 127 (w 137 [] (b 137 (w 151 [3,11] l) (w 151 [3,11] (b 151 (w 191 [3,5,7] l) (w 191 [3,5,7] l))))) (w 137 []
                  l))))))) (w 107 [3,5,7] (b 107 (w 113 [] (b 113 l (w 127 [3] l))) (w 113 [] (b 113 (w 127 [3] (b 127 (w 137 []
                  (b 137 (w 191 [5,7,11] l) (w 191 [3,5,7,11] l))) (w 137 [] l))) (w 127 [3] (b 127 (w 137 [] (b 137 (w 151 [11]
                  l) (w 151 [11] (b 151 (w 191 [3,5,7] l) (w 191 [3,5,7] l))))) (w 137 [] l))))))))))))
                exact run t [31,23,19,5] [61,53,47,37,7,17,67,83,331,661,11] 7 (by decide +kernel)
                  (keepPresent h31 (keepPresent h23 (keepPresent h19 hX))) (by decide) (keepAbsent h61 (keepAbsent h53 (keepAbsent h47 (keepAbsent h37 hY)))) (more (y := 31) (more (y := 23) (more (y := 19) hN)))
      ·
        by_cases h37 : 37 ∈ P
        ·
          by_cases h47 : 47 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 13 [] (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,7] (b 127 (w 211 [3,5,11]
              l) (w 211 [3,5,11] l))) (w 127 [3,7] l))) (w 73 [] (b 73 (w 127 [3,5,7] (b 127 (w 137 [] (b 137 (w 191 [5,11] l)
              (w 191 [3,5,11] l))) (w 137 [] (b 137 l (w 191 [3,5,11] l))))) (w 127 [3,5,7] l))))) (w 71 [3] (b 71 (w 73 [] (b
              73 (w 107 [3,5,7] (b 107 (w 127 [] (b 127 (w 253 [3,5,11] l) (w 253 [3,5,11] l))) (w 127 [] (b 127 (w 137 [] (b
              137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191 [3,5,11] l))))))) (w 107
              [3,5,7] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 137 [] (b 137 (w 191 [3,11] l) (w 191 [3,11] l))) (w 137 []
              l))))))) (w 73 [] (b 73 (w 107 [3,5,7] (b 107 (w 127 [] (b 127 (w 137 [] (b 137 (w 191 [5,11] l) (w 191 [3,5,11]
              l))) (w 137 [] l))) (w 127 [] (b 127 (w 137 [] (b 137 (w 191 [5,7,11] l) (w 191 [3,5,7,11] l))) (w 137 [] (b 137
              (w 191 [5,7,11] l) (w 191 [3,5,7,11] l))))))) (w 107 [3,5,7] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 137 [] (b
              137 (w 191 [3,7,11] l) (w 191 [3,7,11] l))) (w 137 [] l))))))))))))))
            exact run t [47,37,23,19,5] [31,7,17,67,83,331,661,11] 7 (by decide +kernel)
              (keepPresent h47 (keepPresent h37 (keepPresent h23 (keepPresent h19 hX)))) (by decide) (keepAbsent h31 hY) (more (y := 47) (more (y := 37) (more (y := 23) (more (y := 19) hN))))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 13 [] (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5,7] l) (w 127 [3,5,7]
              l))) (w 73 [] (b 73 (w 107 [3,5,7] (b 107 l (w 127 [] l))) (w 107 [3,5,7] (b 107 l (w 127 [] l))))))) (w 71 [3]
              (b 71 (w 73 [] (b 73 (w 107 [5,7] (b 107 l (w 127 [] (b 127 (w 137 [] (b 137 (w 191 [3,5,11] l) (w 191
              [3,5,7,11] l))) (w 137 [] l))))) (w 107 [5,7] (b 107 l (w 127 [] l))))) (w 73 [] (b 73 (w 107 [5,7] (b 107 (w
              127 [] l) (w 127 [] (b 127 (w 137 [] (b 137 (w 191 [5,7,11] l) (w 191 [3,5,7,11] l))) (w 137 [] l))))) (w 107
              [5,7] (b 107 l (w 127 [] l))))))))))))
            exact run t [37,23,19,5] [47,31,7,17,67,83,331,661,11] 7 (by decide +kernel)
              (keepPresent h37 (keepPresent h23 (keepPresent h19 hX))) (by decide) (keepAbsent h47 (keepAbsent h31 hY)) (more (y := 37) (more (y := 23) (more (y := 19) hN)))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 13 [] (w 25 [3] (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 71 [3] (b 71 (w 127 [3,7] l) (w 113 [3,5,7] l))) (w 71
            [3] (b 71 (w 107 [3,5,7] (b 107 l (w 113 [] l))) (w 107 [3,5,7] (b 107 l (w 113 [] (b 113 l (w 127 [] l)))))))))
            (w 53 [] (b 53 (w 71 [3] (b 71 (w 113 [3,5,7] l) (w 107 [3,5,7] l))) (w 71 [3] (b 71 (w 107 [3,5,7] l) (w 107
            [3,5,7] l)))))))))
          exact run t [23,19,5] [37,31,7,17,67,83,331,661,11] 7 (by decide +kernel)
            (keepPresent h23 (keepPresent h19 hX)) (by decide) (keepAbsent h37 (keepAbsent h31 hY)) (more (y := 23) (more (y := 19) hN))
    ·
      by_cases h31 : 31 ∈ P
      ·
        by_cases h37 : 37 ∈ P
        ·
          by_cases h47 : 47 ∈ P
          ·
            by_cases h53 : 53 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [] (w 25 [3] (w 49 [5] (w 61 [] (b 61 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5,11] (b 127 (w 191
                [3,5,11] (b 191 (w 211 [] (b 211 (w 283 [3,11] l) (w 283 [3,11] l))) (w 211 [] l))) (w 191 [3,5,11] l))) (w 127
                [3,5,11] (b 127 (w 191 [3,11] l) (w 191 [3,11] l))))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [11] (b 127 (w
                211 [5,11] l) (w 211 [5,11] l))) (w 127 [11] (b 127 (w 191 [5,11] (b 191 (w 211 [] l) (w 211 [] l))) (w 191
                [5,11] l))))) (w 107 [3,5] (b 107 (w 127 [11] l) (w 127 [11] (b 127 (w 191 [3,11] l) (w 191 [3,11] l))))))))) (w
                71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5] (b 127 (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 127 [3,5] (b 127 (w
                191 [3,5,11] l) (w 191 [3,5,11] l))))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [3] l) (w 127 [3] (b 127 (w 191
                [5,11] l) (w 191 [5,11] l))))) (w 107 [3,5] (b 107 (w 127 [3] l) (w 127 [3] (b 127 (w 191 [3,5,11] l) (w 191
                [3,5,11] l))))))))))))))
              exact run t [53,47,37,31,19,5] [23,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h19 hX))))) (by decide) (keepAbsent h23 hY) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 19) hN)))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [] (w 25 [3] (w 49 [5] (w 61 [] (b 61 (w 71 [3] (b 71 (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [11] (b
                127 (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 127 [11] (b 127 (w 191 [3,5,7,11] (b 191 (w 281 [3,5,11] l) (w
                281 [3,5,11] l))) (w 191 [3,5,7,11] l))))) (w 107 [3,5] (b 107 (w 127 [11] (b 127 (w 191 [3,11] l) (w 191 [3,11]
                l))) (w 127 [11] (b 127 (w 191 [3,7,11] l) (w 191 [3,7,11] l))))))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127
                [11] (b 127 (w 191 [5,11] l) (w 191 [5,11] l))) (w 127 [11] (b 127 (w 191 [5,7,11] (b 191 (w 281 [3,5,11] l) (w
                281 [3,5,11] l))) (w 191 [5,7,11] l))))) (w 107 [3,5] (b 107 (w 127 [11] (b 127 (w 191 [3,11] l) (w 191 [3,11]
                l))) (w 127 [11] (b 127 (w 191 [3,7,11] l) (w 191 [3,7,11] l))))))))) (w 71 [3] (b 71 (w 73 [] (b 73 (w 107
                [3,5] (b 107 (w 127 [3] (b 127 (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 127 [3] (b 127 (w 191 [3,5,7,11] l) (w
                191 [3,5,7,11] l))))) (w 107 [3,5] (b 107 (w 127 [3] l) (w 127 [3] (b 127 (w 191 [3,5,7,11] l) (w 191 [3,5,7,11]
                l))))))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [3] (b 127 (w 191 [5,11] l) (w 191 [5,11] l))) (w 127 [3] (b
                127 (w 191 [5,7,11] l) (w 191 [5,7,11] l))))) (w 107 [3,5] (b 107 (w 127 [3] l) (w 127 [3] (b 127 (w 191
                [3,5,7,11] l) (w 191 [3,5,7,11] l))))))))))))))
              exact run t [47,37,31,19,5] [53,23,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h47 (keepPresent h37 (keepPresent h31 (keepPresent h19 hX)))) (by decide) (keepAbsent h53 (keepAbsent h23 hY)) (more (y := 47) (more (y := 37) (more (y := 31) (more (y := 19) hN))))
          ·
            by_cases h53 : 53 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [] (w 25 [3] (w 49 [5] (w 61 [] (b 61 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5,11] (b 127 (w 191
                [3,5,11] l) (w 191 [3,5,11] l))) (w 127 [3,5,11] l))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [11] l) (w 127
                [11] (b 127 (w 191 [5,7,11] l) (w 191 [5,7,11] l))))) (w 107 [3,5] (b 107 l (w 127 [11] l))))))) (w 71 [3] (b 71
                (w 73 [] (b 73 (w 127 [3,5] l) (w 127 [3,5] l))) (w 73 [] (b 73 (w 107 [3,5] (b 107 l (w 127 [3] l))) (w 107
                [3,5] (b 107 l (w 127 [3] l))))))))))))
              exact run t [53,37,31,19,5] [47,23,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h53 (keepPresent h37 (keepPresent h31 (keepPresent h19 hX)))) (by decide) (keepAbsent h47 (keepAbsent h23 hY)) (more (y := 53) (more (y := 37) (more (y := 31) (more (y := 19) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [] (w 25 [3] (w 49 [5] (w 61 [] (b 61 (w 71 [3] (b 71 (w 73 [] (b 73 (w 107 [5] (b 107 (w 127 [11] (b 127
                (w 191 [3,5,11] l) (w 191 [3,5,11] l))) (w 127 [11] (b 127 (w 191 [3,5,7,11] l) (w 191 [3,5,7,11] l))))) (w 107
                [5] (b 107 (w 127 [11] l) (w 127 [11] (b 127 (w 191 [3,7,11] l) (w 191 [3,7,11] l))))))) (w 73 [] (b 73 (w 107
                [5] (b 107 (w 127 [11] (b 127 (w 191 [5,7,11] l) (w 191 [5,7,11] l))) (w 127 [11] (b 127 (w 191 [5,7,11] l) (w
                191 [5,7,11] l))))) (w 107 [5] (b 107 (w 127 [11] l) (w 127 [11] (b 127 (w 191 [3,7,11] l) (w 191 [3,7,11]
                l))))))))) (w 71 [3] (b 71 (w 73 [] (b 73 (w 107 [5] (b 107 (w 127 [3] l) (w 127 [3] (b 127 (w 191 [3,5,7,11] l)
                (w 191 [3,5,7,11] l))))) (w 107 [5] (b 107 l (w 127 [3] l))))) (w 73 [] (b 73 (w 107 [5] (b 107 (w 127 [3] l) (w
                127 [3] (b 127 (w 191 [5,7,11] l) (w 191 [5,7,11] l))))) (w 107 [5] (b 107 l (w 127 [3] l))))))))))))
              exact run t [37,31,19,5] [53,47,23,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h37 (keepPresent h31 (keepPresent h19 hX))) (by decide) (keepAbsent h53 (keepAbsent h47 (keepAbsent h23 hY))) (more (y := 37) (more (y := 31) (more (y := 19) hN)))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 13 [] (w 25 [3] (w 47 [5] (b 47 (w 53 [] (b 53 (w 61 [] (b 61 (w 71 [3] (b 71 (w 113 [3,5] (b 113 l (w 127
            [11] l))) (w 107 [3,5] (b 107 l (w 113 [] (b 113 (w 127 [11] l) (w 127 [11] l))))))) (w 71 [3] (b 71 (w 113
            [3,5] l) (w 107 [3,5] (b 107 l (w 113 [] l))))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 107 [3,5] (b 107 (w 113 []
            l) (w 113 [] (b 113 (w 127 [11] l) (w 127 [11] (b 127 (w 151 [3,11] l) (w 151 [3,11] l))))))) (w 107 [3,5] (b
            107 (w 113 [] (b 113 l (w 127 [11] l))) (w 113 [] (b 113 (w 127 [11] l) (w 127 [11] (b 127 (w 151 [11] l) (w 151
            [11] l))))))))) (w 71 [3] (b 71 (w 107 [3,5] (b 107 l (w 113 [] (b 113 l (w 127 [3] l))))) (w 107 [3,5] (b 107 l
            (w 113 [] (b 113 (w 127 [3] l) (w 127 [3] l))))))))))) (w 53 [] (b 53 (w 61 [] (b 61 (w 71 [3] (b 71 (w 113
            [3,5] l) (w 107 [3,5] l))) (w 71 [3] (b 71 (w 113 [3,5] l) (w 107 [3,5] l))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w
            107 [3,5] (b 107 l (w 113 [] (b 113 l (w 127 [11] l))))) (w 107 [3,5] (b 107 l (w 113 [] (b 113 l (w 127 [11]
            l))))))) (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] (b 107 l (w 113 [] l)))))))))))))
          exact run t [31,19,5] [37,23,7,17,67,83,331,661,11] 7 (by decide +kernel)
            (keepPresent h31 (keepPresent h19 hX)) (by decide) (keepAbsent h37 (keepAbsent h23 hY)) (more (y := 31) (more (y := 19) hN))
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 13 [] (w 25 [3] (w 37 [5] (b 37 (w 47 [] (b 47 (w 53 [] (b 53 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5] l)
          (w 127 [3,5] l))) (w 73 [] (b 73 (w 107 [3,5] l) (w 107 [3,5] l))))) (w 71 [3] (b 71 (w 73 [] (b 73 (w 107 [3,5]
          (b 107 l (w 127 [] l))) (w 107 [3,5] l))) (w 73 [] (b 73 (w 107 [3,5] (b 107 l (w 127 [] l))) (w 107 [3,5]
          l))))))) (w 53 [] (b 53 (w 71 [3] (b 71 (w 73 [] (b 73 (w 127 [3,5] l) (w 127 [3,5] l))) (w 73 [] (b 73 (w 107
          [3,5] l) (w 107 [3,5] l))))) (w 71 [3] (b 71 (w 73 [] (b 73 (w 107 [5] l) (w 107 [5] l))) (w 73 [] (b 73 (w 107
          [5] l) (w 107 [5] l))))))))) (w 47 [] (b 47 (w 53 [] (b 53 (w 71 [3] (b 71 (w 113 [3,5] l) (w 107 [3,5] l))) (w
          71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))))) (w 53 [] (b 53 (w 71 [3] (b 71 l (w 107 [3,5] l))) (w 71 [3] (b
          71 (w 107 [3,5] l) (w 107 [3,5] l)))))))))))
        exact run t [19,5] [31,23,7,17,67,83,331,661,11] 7 (by decide +kernel)
          (keepPresent h19 hX) (by decide) (keepAbsent h31 (keepAbsent h23 hY)) (more (y := 19) hN)
  ·
    by_cases h23 : 23 ∈ P
    ·
      by_cases h29 : 29 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 13 [] (w 25 [3] (w 31 [] (b 31 (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 61 [3] (b 61 (w 121 [3,5,7] (w 127 [11] (b
          127 (w 137 [] (b 137 (w 211 [11] l) (w 173 [] l))) (w 137 [] l)))) (w 121 [3,5,7] l))) (w 61 [3] (b 61 (w 71 [3]
          (b 71 (w 127 [3,5,7,11] (b 127 (w 137 [] (b 137 (w 173 [3] l) (w 173 [3,11] l))) (w 137 [] (b 137 l (w 173
          [3,11] l))))) (w 107 [3,5,7] (b 107 (w 127 [5,11] l) (w 127 [5,11] (b 127 (w 137 [] (b 137 (w 173 [11] l) (w 173
          [7,11] l))) (w 137 [] (b 137 l (w 173 [7,11] l))))))))) (w 71 [3] (b 71 (w 127 [3,5,7] l) (w 107 [3,5,7] (b 107
          l (w 127 [3,5] l))))))))) (w 53 [] (b 53 (w 61 [3] (b 61 (w 71 [3] (b 71 (w 127 [3,5,7,11] l) (w 127 [3,5,7,11]
          l))) (w 71 [3] (b 71 (w 127 [3,5,7] l) (w 127 [3,5,7] l))))) (w 61 [3] (b 61 (w 71 [3] (b 71 (w 107 [5,7] (b 107
          l (w 127 [5,11] l))) (w 107 [5,7] (b 107 l (w 127 [5,11] l))))) (w 71 [3] (b 71 (w 107 [5,7] (b 107 l (w 127
          [3,5] l))) (w 107 [5,7] (b 107 l (w 127 [3,5] l))))))))))) (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 105 [3,5,7] l) (w
          71 [3] (b 71 (w 127 [3,5,7] l) (w 107 [3,5,7] l))))) (w 53 [] (b 53 (w 71 [3] (b 71 l (w 127 [3,5,7] l))) (w 71
          [3] (b 71 (w 107 [5,7] l) (w 107 [5,7] l)))))))))))
        exact run t [29,23,5] [19,7,17,67,83,331,661,11] 7 (by decide +kernel)
          (keepPresent h29 (keepPresent h23 hX)) (by decide) (keepAbsent h19 hY) (more (y := 29) (more (y := 23) hN))
      ·
        by_cases h31 : 31 ∈ P
        ·
          by_cases h47 : 47 ∈ P
          ·
            by_cases h53 : 53 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [3] (w 25 [3] (w 49 [3,5] (w 59 [] (b 59 (w 61 [] (b 61 (w 121 [3,5,7] l) (w 121 [3,5,7] l))) (w 61 [] (b
                61 (w 71 [3] (b 71 (w 79 [] (b 79 (w 127 [3,7,11] l) (w 127 [3,7,11] l))) (w 79 [] (b 79 (w 127 [3,5,7,11] l) (w
                89 [] (b 89 (w 127 [3,7,11] l) (w 127 [3,5,7,11] l))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 127 [3,7] l) (w 127
                [3,7] l))) (w 79 [] (b 79 (w 127 [3,5,7] l) (w 89 [] (b 89 l (w 127 [3,5,7] l))))))))))))))
              exact run t [53,47,31,23,5] [29,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h53 (keepPresent h47 (keepPresent h31 (keepPresent h23 hX)))) (by decide) (keepAbsent h29 (keepAbsent h19 hY)) (more (y := 53) (more (y := 47) (more (y := 31) (more (y := 23) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [3] (w 25 [3] (w 49 [3,5] (w 59 [] (b 59 (w 61 [] (b 61 (w 71 [3] (b 71 (w 127 [3,5,7,11] l) (w 107
                [3,5,7] (b 107 l (w 127 [3,11] l))))) (w 71 [3] (b 71 (w 127 [3,5,7] l) (w 107 [3,5,7] (b 107 l (w 127 [3]
                l))))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [3,5,7] (b 107 (w 127 [11] l) (w 127 [11] (b 127
                (w 137 [] (b 137 (w 157 [3,11] l) (w 157 [3,11] l))) (w 137 [] l))))) (w 89 [] (b 89 (w 127 [3,5,7,11] l) (w 107
                [3,5,7] (b 107 l (w 127 [7,11] l))))))) (w 79 [] (b 79 (w 107 [3,5,7] (b 107 (w 127 [11] l) (w 127 [11] (b 127
                (w 137 [] (b 137 (w 157 [11] l) (w 157 [11] l))) (w 137 [] l))))) (w 89 [] (b 89 (w 107 [3,5,7] (b 107 l (w 127
                [11] l))) (w 107 [3,5,7] (b 107 (w 127 [7,11] l) (w 127 [7,11] l))))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107
                [3,5,7] (b 107 l (w 127 [3] l))) (w 89 [] (b 89 (w 127 [3,5,7] l) (w 107 [3,5,7] (b 107 l (w 127 [3,7] l)))))))
                (w 79 [] (b 79 (w 107 [3,5,7] (b 107 l (w 127 [3] l))) (w 89 [] (b 89 (w 107 [3,5,7] l) (w 107 [3,5,7] (b 107 l
                (w 127 [3,7] l))))))))))))))))
              exact run t [47,31,23,5] [53,29,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h47 (keepPresent h31 (keepPresent h23 hX))) (by decide) (keepAbsent h53 (keepAbsent h29 (keepAbsent h19 hY))) (more (y := 47) (more (y := 31) (more (y := 23) hN)))
          ·
            by_cases h53 : 53 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [3] (w 25 [3] (w 49 [3,5] (w 59 [] (b 59 (w 61 [] (b 61 (w 71 [3] (b 71 (w 127 [3,7,11] l) (w 127
                [3,5,7,11] l))) (w 71 [3] (b 71 (w 127 [3,7] l) (w 127 [3,5,7] l))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 79 [] (b
                79 (w 127 [3,5,7,11] l) (w 127 [3,5,7,11] l))) (w 79 [] (b 79 (w 107 [3,5,7] (b 107 l (w 127 [11] l))) (w 89 []
                (b 89 l (w 107 [3,5,7] l))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 127 [3,5,7] l) (w 127 [3,5,7] l))) (w 79 [] (b
                79 (w 107 [3,5,7] l) (w 89 [] (b 89 l (w 107 [3,5,7] l))))))))))))))
              exact run t [53,31,23,5] [47,29,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h53 (keepPresent h31 (keepPresent h23 hX))) (by decide) (keepAbsent h47 (keepAbsent h29 (keepAbsent h19 hY))) (more (y := 53) (more (y := 31) (more (y := 23) hN)))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 13 [3] (w 25 [3] (w 49 [3,5] (w 59 [] (b 59 (w 61 [] (b 61 (w 71 [3] (b 71 (w 107 [5,7] (b 107 l (w 127
                [3,11] l))) (w 107 [5,7] (b 107 l (w 127 [3,11] l))))) (w 71 [3] (b 71 (w 107 [5,7] l) (w 107 [5,7] l))))) (w 61
                [] (b 61 (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [5,7] (b 107 l (w 127 [11] l))) (w 89 [] (b 89 (w 127 [5,7,11] l)
                (w 107 [5,7] (b 107 l (w 127 [7,11] l))))))) (w 79 [] (b 79 (w 107 [5,7] (b 107 l (w 127 [11] l))) (w 89 [] (b
                89 (w 107 [5,7] l) (w 107 [5,7] (b 107 l (w 127 [7,11] l))))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [5,7] l)
                (w 89 [] (b 89 l (w 107 [5,7] l))))) (w 79 [] (b 79 (w 107 [5,7] (b 107 l (w 127 [3] l))) (w 89 [] (b 89 l (w
                107 [5,7] l))))))))))))))
              exact run t [31,23,5] [53,47,29,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
                (keepPresent h31 (keepPresent h23 hX)) (by decide) (keepAbsent h53 (keepAbsent h47 (keepAbsent h29 (keepAbsent h19 hY)))) (more (y := 31) (more (y := 23) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 13 [3] (w 25 [3] (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 59 [] (b 59 (w 117 [3,5,7] l) (w 71 [3] (b 71 (w 79 []
            l) (w 79 [] l))))) (w 59 [] (b 59 (w 71 [3] (b 71 (w 127 [3,5,7] l) (w 107 [3,5,7] l))) (w 71 [3] (b 71 (w 79 []
            (b 79 (w 107 [3,5,7] l) (w 89 [] l))) (w 79 [] (b 79 (w 107 [3,5,7] l) (w 89 [] (b 89 l (w 107 [3,5,7]
            l))))))))))) (w 53 [] (b 53 (w 59 [] (b 59 (w 71 [3] l) (w 71 [3] l))) (w 59 [] (b 59 (w 71 [3] (b 71 (w 107
            [5,7] l) (w 107 [5,7] l))) (w 71 [3] (b 71 (w 79 [] l) (w 79 [] (b 79 (w 107 [5,7] l) (w 89 [] l)))))))))))))
          exact run t [23,5] [31,29,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
            (keepPresent h23 hX) (by decide) (keepAbsent h31 (keepAbsent h29 (keepAbsent h19 hY))) (more (y := 23) hN)
    ·
      by_cases h29 : 29 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 13 [] (w 25 [3] (w 31 [] (b 31 (w 47 [5] (b 47 (w 53 [] (b 53 (w 61 [3] (b 61 (w 71 [3] (b 71 (w 127 [3,5,11]
          l) (w 127 [3,5,11] l))) (w 71 [3] (b 71 (w 127 [3,5] l) (w 127 [3,5] l))))) (w 61 [3] (b 61 (w 71 [3] (b 71 (w
          107 [3,5] l) (w 107 [3,5] (b 107 l (w 127 [5,11] l))))) (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))))))) (w
          53 [] (b 53 (w 61 [3] (b 61 (w 71 [3] (b 71 (w 127 [3,5,11] l) (w 107 [3,5] l))) (w 71 [3] (b 71 (w 127 [3,5] l)
          (w 107 [3,5] l))))) (w 61 [3] (b 61 (w 71 [3] (b 71 (w 107 [5] l) (w 107 [5] l))) (w 71 [3] (b 71 (w 107 [5] l)
          (w 107 [5] l))))))))) (w 47 [5] (b 47 (w 53 [] (b 53 (w 71 [3] l) (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5]
          l))))) (w 53 [] (b 53 (w 71 [3] l) (w 71 [3] l)))))))))
        exact run t [29,5] [23,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
          (keepPresent h29 hX) (by decide) (keepAbsent h23 (keepAbsent h19 hY)) (more (y := 29) hN)
      ·
        by_cases h31 : 31 ∈ P
        ·
          by_cases h47 : 47 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 13 [3] (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 59 [] (b 59 (w 61 [] (b 61 (w 71 [3] (b 71 (w 127 [3,11] l) (w
              127 [3,5,11] l))) (w 71 [3] (b 71 (w 127 [3] l) (w 127 [3,5] l))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 79 [] (b
              79 (w 127 [3,5,11] l) (w 127 [3,5,7,11] l))) (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [] (b 89 l (w 107 [3,5]
              l))))))) (w 71 [3] (b 71 (w 79 [] l) (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [] l))))))))) (w 59 [] (b 59 (w 61 []
              (b 61 (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))) (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))))) (w
              61 [] (b 61 (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [] (b 89 l (w 107 [3,5] l))))) (w 79 [] (b 79
              (w 107 [3,5] l) (w 89 [] (b 89 l (w 107 [3,5] l))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [3,5] l) (w 89 []
              (b 89 l (w 107 [3,5] l))))) (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [] (b 89 l (w 107 [3,5] l))))))))))))))))
            exact run t [47,31,5] [29,23,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
              (keepPresent h47 (keepPresent h31 hX)) (by decide) (keepAbsent h29 (keepAbsent h23 (keepAbsent h19 hY))) (more (y := 47) (more (y := 31) hN))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 13 [3] (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 59 [] (b 59 (w 61 [] (b 61 (w 71 [3] (b 71 (w 127 [3,5,11] l)
              (w 107 [3,5] l))) (w 71 [3] (b 71 l (w 107 [3,5] l))))) (w 61 [] (b 61 (w 71 [3] (b 71 (w 79 [] l) (w 79 [] (b
              79 (w 107 [3,5] l) (w 89 [] l))))) (w 71 [3] (b 71 (w 79 [] l) (w 79 [] l))))))) (w 59 [] (b 59 (w 61 [] (b 61
              (w 71 [3] (b 71 (w 107 [5] l) (w 107 [5] l))) (w 71 [3] (b 71 (w 107 [5] l) (w 107 [5] l))))) (w 61 [] (b 61 (w
              71 [3] (b 71 (w 79 [] (b 79 (w 107 [5] l) (w 89 [] l))) (w 79 [] (b 79 (w 107 [5] l) (w 89 [] (b 89 l (w 107 [5]
              l))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [5] l) (w 89 [] l))) (w 79 [] (b 79 (w 107 [5] l) (w 89 []
              l))))))))))))))
            exact run t [31,5] [47,29,23,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
              (keepPresent h31 hX) (by decide) (keepAbsent h47 (keepAbsent h29 (keepAbsent h23 (keepAbsent h19 hY)))) (more (y := 31) hN)
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 13 [3] (w 25 [3] (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 59 [] (b 59 (w 71 [3] l) (w 71 [3] l))) (w 59 [] (b 59
            (w 71 [3] (b 71 l (w 107 [3,5] l))) (w 71 [3] (b 71 (w 79 [] l) (w 79 [] l))))))) (w 53 [] (b 53 (w 59 [] (b 59
            l (w 71 [3] l))) (w 59 [] (b 59 (w 71 [3] l) (w 71 [3] l)))))))))
          exact run t [5] [31,29,23,19,7,17,67,83,331,661,11] 7 (by decide +kernel)
            hX (by decide) (keepAbsent h31 (keepAbsent h29 (keepAbsent h23 (keepAbsent h19 hY)))) hN

-- e11_no23_31 uses 37 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e11_no23_31 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*8192*∏ p ∈ P, (p+1) = 2^(m+1)*6561*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(8+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([5,11] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([7,17,67,83,331,661,23,31] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 13 → p ∈ ([5,11] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 8) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 13 → p ∈ X) : ∀ p ∈ P, p < 13 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h19 : 19 ∈ P
  ·
    by_cases h37 : 37 ∈ P
    ·
      by_cases h43 : 43 ∈ P
      ·
        by_cases h47 : 47 ∈ P
        ·
          by_cases h53 : 53 ∈ P
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 73 [3] (b 73 (w 127 [3,5] (b 127 (w 211 [3,5,11] (b 211 (w 283 [3,11] (b 283 (w 421 [3,7]
                (b 421 (w 751 [3,5,7,11] (b 751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w 751 [3,5,7,11] (b 751 (w 1501 [3,5]
                l) (w 1501 [3,5] l))))) (w 421 [3,7] (b 421 (w 751 [3,7,11] (b 751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w
                751 [3,7,11] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l))))))) (w 283 [3,11] (b 283 (w 565 [3,7] (w 751 [3,5,11]
                l)) (w 565 [3,7] (w 751 [3,11] l)))))) (w 211 [3,5,11] (b 211 (w 283 [3] (b 283 (w 421 [3,7] (b 421 (w 751
                [3,5,7,11] l) (w 751 [3,5,7,11] l))) (w 421 [3,7] (b 421 (w 751 [3,7,11] l) (w 751 [3,7,11] l))))) (w 283 [3] (b
                283 (w 565 [3,7] l) (w 565 [3,7] l))))))) (w 127 [3,5] (b 127 (w 211 [3,11] (b 211 (w 283 [3,11] (b 283 (w 421
                [3,5,7] (b 421 (w 751 [3,5,7] l) (w 751 [3,5,7] l))) (w 421 [3,5,7] (b 421 (w 751 [3,7] l) (w 751 [3,7] l)))))
                (w 283 [3,11] (b 283 (w 565 [3,5,7] l) (w 565 [3,5,7] l))))) (w 211 [3,11] (b 211 (w 283 [3] (b 283 (w 421
                [3,5,7] l) (w 421 [3,5,7] l))) (w 283 [3] (b 283 (w 565 [3,5,7] l) (w 565 [3,5,7] l)))))))))))
              exact run t [71,53,47,43,37,19,5,11] [7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))))) (by decide) hY (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN))))))
            ·
              by_cases h73 : 73 ∈ P
              ·
                by_cases h127 : 127 ∈ P
                ·
                  by_cases h191 : 191 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,5,11] (w 211 [] (b 211 (w 257 [3,11] (b 257 (w 421 [3] (b 421 (w 751
                      [3,7,11] l) (w 751 [3,7,11] l))) (w 281 [] (b 281 (w 421 [3,7] (b 421 (w 841 [3,7,11] l) (w 841 [3,7,11] l))) (w
                      383 [3,7] (b 383 (w 421 [] (b 421 (w 751 [3,7,11] l) (w 751 [3,7,11] l))) (w 421 [] (b 421 (w 563 [3,5,7,19] (b
                      563 (w 1125 [3,5,7,11,29] l) (w 751 [3,11] l))) (w 563 [3,5,7,19] (b 563 (w 1125 [3,5,7,11] l) (w 751 [3,11]
                      l))))))))))) (w 257 [3,11] (b 257 (w 513 [3,7] (w 751 [3,11] l)) (w 281 [] (b 281 (w 561 [3,7] l) (w 317 [3] (b
                      317 (w 633 [3,7,11] l) (w 383 [3,7] (b 383 (w 751 [3,7,11] l) (w 563 [3,5,7,19] l)))))))))))))))
                    exact run t [191,127,73,53,47,43,37,19,5,11] [71,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                      (keepPresent h191 (keepPresent h127 (keepPresent h73 (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))))))) (by decide) (keepAbsent h71 hY) (more (y := 191) (more (y := 127) (more (y := 73) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN))))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,5,11] (w 211 [] (b 211 (w 257 [3,11] (b 257 (w 281 [] (b 281 (w 421
                      [3] (b 421 (w 841 [3,7,11] l) (w 841 [3,7,11] l))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [3,7,11] l) (w 751
                      [3,7,11] l))) (w 421 [] (b 421 (w 563 [3,7,19] l) (w 563 [3,7,19] l))))))) (w 281 [] (b 281 (w 383 [3,7] (b 383
                      (w 421 [] (b 421 (w 841 [3,7,11] l) (w 841 [3,7,11] l))) (w 421 [] (b 421 (w 761 [3,5,7,11,19] l) (w 761
                      [3,5,7,11,19] l))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,5,7,19] (b 563 (w 1125 [3,5,11,29] l) (w 751
                      [3,11] l))) (w 563 [3,5,7,19] l))) (w 421 [] (b 421 (w 563 [3,5,7,19] l) (w 563 [3,5,7,19] l))))))))) (w 257
                      [3,11] (b 257 (w 281 [] (b 281 (w 561 [3,7] l) (w 317 [3] (b 317 (w 633 [3,7,11] l) (w 383 [3] (b 383 (w 751
                      [3,7,11] l) (w 563 [3,7,19] l))))))) (w 281 [] (b 281 (w 317 [3] (b 317 (w 633 [3,7,11] l) (w 383 [7] (b 383 (w
                      765 [3,7,11] l) (w 761 [3,5,7,11,19] l))))) (w 317 [3,7] (b 317 (w 383 [3,7] (b 383 (w 751 [3,7,11] l) (w 563
                      [3,5,7,19] l))) (w 383 [3,7] (b 383 (w 563 [3,5,7,19] l) (w 563 [3,5,7,19] l)))))))))))))))
                    exact run t [127,73,53,47,43,37,19,5,11] [191,71,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                      (keepPresent h127 (keepPresent h73 (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))))) (by decide) (keepAbsent h191 (keepAbsent h71 hY)) (more (y := 127) (more (y := 73) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 257 [3] (b 257 (w 421 [3] l) (w 281
                    [] (b 281 (w 421 [3,7] l) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 751 [3,7,11] l) (w 751 [3,7,11] l))) (w 421 []
                    (b 421 (w 563 [5,7,19] l) (w 563 [5,7,19] l))))))))) (w 257 [3] (b 257 (w 513 [3,7] l) (w 281 [] (b 281 (w 561
                    [3,7] l) (w 317 [3] (b 317 (w 633 [3,7,11] l) (w 383 [3,7] l))))))))) (w 211 [] (b 211 (w 257 [3] (b 257 (w 281
                    [] (b 281 (w 421 [3] l) (w 383 [3] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 257 [3] (b 257
                    (w 281 [] (b 281 (w 561 [3,7] l) (w 317 [3] (b 317 l (w 383 [3] l))))) (w 281 [] (b 281 (w 317 [3] (b 317 l (w
                    383 [7] l))) (w 317 [3,7] (b 317 l (w 383 [3,7] l))))))))))))))
                  exact run t [73,53,47,43,37,19,5,11] [127,71,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                    (keepPresent h73 (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))))) (by decide) (keepAbsent h127 (keepAbsent h71 hY)) (more (y := 73) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 127 [3] (b 127 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 257 [3,11,13] (b 257
                  (w 421 [3,5] l) (w 281 [] (b 281 (w 421 [3,5,7] l) (w 383 [3,5,7] (b 383 (w 421 [] (b 421 (w 751 [3,7] l) (w 751
                  [3,7] l))) (w 421 [] l))))))) (w 257 [3,11,13] (b 257 (w 513 [3,5,7] l) (w 281 [] (b 281 (w 561 [3,5,7] l) (w
                  317 [5] (b 317 (w 633 [3,7] l) (w 383 [3,7] l))))))))) (w 211 [] (b 211 (w 257 [3,11,13] (b 257 (w 281 [] (b 281
                  (w 421 [5] l) (w 383 [3,5] l))) (w 281 [] (b 281 (w 383 [5,7] l) (w 383 [3,5,7] l))))) (w 257 [3,11,13] (b 257
                  (w 281 [] (b 281 (w 561 [3,5,7] l) (w 317 [5] (b 317 l (w 383 [3] l))))) (w 281 [] (b 281 (w 317 [5] (b 317 l (w
                  383 [7] l))) (w 317 [5,7] (b 317 (w 383 [3,7] l) (w 383 [3,7] l))))))))))) (w 191 [3,11] (b 191 (w 211 [] (b 211
                  (w 257 [3,13] (b 257 (w 421 [3,5] l) (w 281 [] (b 281 (w 421 [3,5,7] l) (w 383 [3,5,7] l))))) (w 257 [3,13] (b
                  257 (w 513 [3,5,7] l) (w 281 [] (b 281 l (w 317 [5] l))))))) (w 211 [] (b 211 (w 257 [3,13] (b 257 (w 281 [] l)
                  (w 281 [] (b 281 l (w 383 [3,5,7] l))))) (w 257 [3,13] (b 257 l (w 281 [] l))))))))))))
                exact run t [53,47,43,37,19,5,11] [73,71,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h73 (keepAbsent h71 hY)) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))
          ·
            by_cases h71 : 71 ∈ P
            ·
              by_cases h73 : 73 ∈ P
              ·
                by_cases h107 : 107 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3,5] (w 127 [] (b 127 (w 253 [3,5,11] (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565
                    [3,7] l)))) (w 253 [3,5,11] (w 283 [3] (b 283 (w 565 [3,7] l) (w 565 [3,7] l)))))))))
                  exact run t [107,73,71,47,43,37,19,5,11] [53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                    (keepPresent h107 (keepPresent h73 (keepPresent h71 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))))) (by decide) (keepAbsent h53 hY) (more (y := 107) (more (y := 73) (more (y := 71) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))))
                ·
                  by_cases h127 : 127 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,5,11] (b 191 (w 257 [3,11] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      565 [3,7] (w 1123 [3,5,7,11,13] l)) (w 565 [3,7] l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 751 [3,5,7,11] l) (w
                      563 [3,7,19] (b 563 l (w 751 [5,11] l))))) (w 383 [3] (b 383 (w 751 [3,7,11] l) (w 563 [3,5,7,19] l))))))) (w
                      281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 765 [3,5,7,11] l) (w 761 [3,5,7,11,19] l))) (w 383 [3,7]
                      (b 383 (w 765 [3,7,11] l) (w 761 [3,5,7,11,19] l))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [3,5,7,19] (b
                      563 (w 1125 [3,5,7,11] l) (w 751 [3,5,11] l))) (w 563 [3,5,7,19] l))) (w 383 [3,7] (b 383 (w 563 [3,5,7,19] l)
                      (w 563 [3,5,7,19] l))))))))) (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3] (b 383 (w 765
                      [3,5,7,11] l) (w 761 [3,5,7,11,19] l))) (w 383 [3] (b 383 (w 765 [3,7,11] l) (w 761 [3,5,7,11,19] l))))) (w 283
                      [] (b 283 (w 383 [3,7] (b 383 (w 563 [3,7,19] l) (w 563 [3,7,19] l))) (w 383 [3,7] (b 383 (w 563 [3,5,7,19] l)
                      (w 563 [3,5,7,19] l))))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 761 [3,5,7,11,19] l) (w 761
                      [3,5,7,11,19] l))) (w 383 [3,7] (b 383 (w 761 [3,5,7,11,19] l) (w 761 [3,5,7,11,19] l))))) (w 283 [] (b 283 (w
                      383 [3,7] (b 383 (w 563 [3,5,7,19] l) (w 431 [] (b 431 l (w 563 [3,5,7,19] l))))) (w 383 [3,7] (b 383 (w 563
                      [3,5,7,19] l) (w 431 [5] (b 431 l (w 563 [3,5,7,19] l))))))))))))))))
                    exact run t [127,73,71,47,43,37,19,5,11] [107,53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                      (keepPresent h127 (keepPresent h73 (keepPresent h71 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))))) (by decide) (keepAbsent h107 (keepAbsent h53 hY)) (more (y := 127) (more (y := 73) (more (y := 71) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,5,11] (b 191 (w 257 [3] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 751 [3,5,7,11] l) (w 563 [3,7,19] l))) (w
                      383 [3] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 765 [3,5,7,11] l) (w 765 [3,5,7,11,19]
                      l))) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [5,7,19] l) (w 563 [5,7,19] l))) (w 383 [3,7]
                      (b 383 (w 563 [5,7,19] l) (w 563 [5,7,19] l))))))))) (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 281 [] (b 281 (w 283 [] (b
                      283 (w 383 [3,7] l) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))))))))))
                    exact run t [73,71,47,43,37,19,5,11] [127,107,53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                      (keepPresent h73 (keepPresent h71 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))))) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h53 hY))) (more (y := 73) (more (y := 71) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 253 [3,11] (w 283 [3,11] (b 283 (w 565
                  [3,5,7] l) (w 565 [3,5,7] l)))) (w 253 [3,11] l))) (w 127 [] (b 127 (w 191 [3,11] (b 191 (w 257 [3,11,13] (b 257
                  (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,5,7] l) (w 565 [3,5,7] l))) (w 283 [] (b 283 (w 383 [3,5] (b 383 (w
                  751 [3,5,7] l) (w 443 [] l))) (w 383 [3,5] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,5,7] (b 383 (w 765
                  [3,5,7] l) (w 443 [] l))) (w 383 [3,5,7] l))) (w 283 [] (b 283 (w 383 [3,5,7] (b 383 (w 443 [] l) (w 443 [] l)))
                  (w 383 [3,5,7] l))))))) (w 257 [3,5,11,13] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [5] l) (w 383 [5]
                  l))) (w 283 [] (b 283 (w 383 [3,5,7] l) (w 383 [3,5,7] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [5,7] l)
                  (w 383 [5,7] l))) (w 283 [] (b 283 (w 383 [3,5,7] l) (w 383 [3,5,7] l))))))))) (w 191 [3,11] (b 191 (w 257
                  [3,13] (b 257 (w 281 [] (b 281 l (w 283 [] l))) (w 281 [] (b 281 l (w 283 [] (b 283 (w 383 [3,5,7] l) (w 383
                  [3,5,7] l))))))) (w 257 [3,5,13] (b 257 (w 281 [] l) (w 281 [] l))))))))))))
                exact run t [71,47,43,37,19,5,11] [73,53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h71 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h73 (keepAbsent h53 hY)) (more (y := 71) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))
            ·
              by_cases h73 : 73 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 191 [3,5,11] (b 191 (w 257 [3,11] (b 257 (w
                  513 [3,7] l) (w 281 [] (b 281 (w 561 [3,7] l) (w 383 [3,7] (b 383 (w 751 [3,7,11] l) (w 563 [3,5,7,19] l)))))))
                  (w 257 [3,11] (b 257 (w 281 [] (b 281 (w 561 [3,7] l) (w 383 [3] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383
                  [3,7] l))))))) (w 191 [3,5,11] (b 191 (w 257 [3] (b 257 (w 513 [3,7] l) (w 281 [] (b 281 (w 561 [3,7] l) (w 383
                  [3,7] l))))) (w 257 [3] (b 257 (w 281 [] l) (w 281 [] (b 281 l (w 383 [3,7] l))))))))) (w 127 [] (b 127 (w 191
                  [3,5,7,11] (b 191 (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [3,7] (b 383 (w 761 [3,7,11,19] l) (w 761
                  [3,5,7,11,19] l))) (w 383 [3,7] (b 383 (w 563 [3,7,19] l) (w 431 [] l))))) (w 281 [] (b 281 (w 383 [3,7] (b 383
                  (w 761 [3,5,7,11,19] l) (w 431 [] l))) (w 383 [3,7,17] (b 383 (w 431 [] (b 431 l (w 563 [3,5,7,19] l))) (w 431
                  [] l))))))) (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [3,7] l) (w 383 [3,7,17] l))) (w 281 [] (b 281 (w 383
                  [3,7,17] l) (w 383 [3,7,17] l))))))) (w 191 [3,5,7,11] (b 191 (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 383 [3,7]
                  l) (w 383 [3,7] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383 [3,7,17] l))))) (w 257 [3,5] (b 257 (w 281 [] (b
                  281 l (w 383 [3,7,17] l))) (w 281 [] (b 281 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))))))))))))
                exact run t [73,47,43,37,19,5,11] [71,53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h73 (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h71 (keepAbsent h53 hY)) (more (y := 73) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 191 [3,11] (b 191 (w 257 [3,11,13] (b 257
                  (w 513 [3,5,7] l) (w 281 [] (b 281 (w 561 [3,5,7] l) (w 383 [3,5,7] l))))) (w 257 [3,11,13] (b 257 (w 281 [] l)
                  (w 281 [] (b 281 l (w 383 [3,5,7] l))))))) (w 191 [3,11] (b 191 (w 257 [3,13] l) (w 257 [3,13] l))))) (w 127 []
                  (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11,13] (b 257 (w 281 [] (b 281 (w 383 [3,5,7] l) (w 383 [3,5,7] l)))
                  (w 281 [] (b 281 (w 383 [3,5,7] l) (w 383 [3,5,7,17] l))))) (w 257 [3,5,11,13] (b 257 (w 281 [] (b 281 l (w 383
                  [3,5,7,17] l))) (w 281 [] (b 281 (w 383 [5,7,17] l) (w 383 [3,5,7,17] l))))))) (w 191 [3,7,11] (b 191 (w 257
                  [3,5,13] (b 257 l (w 281 [] l))) (w 257 [3,5,13] l))))))))))
                exact run t [47,43,37,19,5,11] [73,71,53,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h47 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h73 (keepAbsent h71 (keepAbsent h53 hY))) (more (y := 47) (more (y := 43) (more (y := 37) (more (y := 19) hN))))
        ·
          by_cases h53 : 53 ∈ P
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 73 [3] (b 73 (w 127 [3,5] (b 127 (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283 [3,11] (b 283
                (w 421 [3,7] (b 421 (w 841 [3,5,7,11] l) (w 841 [3,5,7,11] l))) (w 421 [3,7] (b 421 (w 841 [3,7,11] l) (w 841
                [3,7,11] l))))) (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))) (w 211 [] (b 211 (w 257 [3,11] (b 257
                (w 283 [] (b 283 (w 421 [3] l) (w 421 [3] l))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 841
                [3,5,7,11] l) (w 841 [3,5,7,11] l))) (w 421 [] l))) (w 383 [3,7] l))))) (w 257 [3,11] (b 257 (w 283 [] (b 283 (w
                565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 317 [3] (b 317 (w 633 [3,5,7,11] l) (w 383 [7] l))) (w 317
                [3] (b 317 (w 633 [3,7,11] l) (w 383 [7] l))))))))))) (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283 [3] (b 283 (w
                421 [3,7] l) (w 421 [3,7] l))) (w 283 [3] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))) (w 211 [] (b 211 (w 257 [3]
                (b 257 (w 283 [] l) (w 283 [] l))) (w 257 [3] l))))))) (w 127 [3,5] (b 127 (w 191 [3] (b 191 (w 211 [] (b 211 (w
                283 [3,11] (b 283 (w 421 [3,5,7] l) (w 421 [3,5,7] l))) (w 283 [3,11] (b 283 (w 565 [3,5,7] l) (w 565 [3,5,7]
                l))))) (w 211 [] (b 211 (w 257 [3,11,13] (b 257 (w 283 [] l) (w 283 [] (b 283 (w 383 [5,7] l) (w 383 [5,7]
                l))))) (w 257 [3,11,13] (b 257 l (w 283 [] l))))))) (w 191 [3] (b 191 (w 211 [] (b 211 (w 283 [3] l) (w 283 [3]
                l))) (w 211 [] l)))))))))
              exact run t [71,53,43,37,19,5,11] [47,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h53 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h47 hY) (more (y := 71) (more (y := 53) (more (y := 43) (more (y := 37) (more (y := 19) hN)))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 73 [3] (b 73 (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 211 [3,5] (b 211 (w 421 [3,7,11] l)
                (w 421 [3,7,11] l))) (w 211 [3,5] l))) (w 127 [] (b 127 (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 257 [3,11] (b
                257 (w 383 [3] l) (w 383 [3,7] l))) (w 257 [3,11] (b 257 (w 317 [3] l) (w 317 [3,7] (b 317 l (w 383 [3,7]
                l))))))) (w 211 [] (b 211 (w 257 [3,5,11] (b 257 (w 383 [3,7] l) (w 383 [3,7] l))) (w 257 [3,5,11] (b 257 (w 317
                [3,7] l) (w 317 [3,7] l))))))) (w 191 [3,5,11] (b 191 (w 211 [] (b 211 (w 257 [3] (b 257 l (w 383 [3,7] l))) (w
                257 [3] l))) (w 211 [] (b 211 (w 257 [3,5] l) (w 257 [3,5] l))))))))) (w 107 [3,5] (b 107 (w 127 [] (b 127 (w
                211 [3] (b 211 (w 421 [3,5,7,11] l) (w 421 [3,5,7,11] l))) (w 211 [3] l))) (w 127 [] (b 127 (w 191 [3,11] (b 191
                (w 211 [] (b 211 (w 257 [3,11,13] (b 257 (w 383 [3,5] l) (w 383 [3,5,7] l))) (w 257 [3,11,13] (b 257 l (w 317
                [5,7] l))))) (w 211 [] (b 211 (w 257 [3,5,11,13] (b 257 l (w 383 [5,7] l))) (w 257 [3,5,11,13] l))))) (w 191
                [3,11] (b 191 (w 211 [] l) (w 211 [] l)))))))))))
              exact run t [53,43,37,19,5,11] [71,47,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h53 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h71 (keepAbsent h47 hY)) (more (y := 53) (more (y := 43) (more (y := 37) (more (y := 19) hN))))
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 73 [3] (b 73 (w 107 [5] (b 107 (w 127 [] (b 127 (w 191 [3,5] (b 191 (w 283 [3,11] (b 283
                (w 565 [3,7] l) (w 565 [3,7] l))) (w 257 [3,11] (b 257 (w 283 [] l) (w 283 [] (b 283 (w 383 [3,7] l) (w 383
                [3,7] l))))))) (w 191 [3,5] (b 191 (w 283 [3] l) (w 257 [3] l))))) (w 127 [] (b 127 (w 191 [3,5,7,11] (b 191 (w
                257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383
                [3,7] l))))) (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383
                [3,7,17] l) (w 383 [3,7,17] l))))))) (w 191 [3,5,7,11] (b 191 (w 257 [3,5] (b 257 l (w 283 [] l))) (w 257 [3,5]
                l))))))) (w 107 [5] (b 107 (w 127 [] (b 127 (w 191 [3] (b 191 (w 283 [3,11] l) (w 257 [3,11,13] l))) (w 191 [3]
                l))) (w 127 [] (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11,13] (b 257 (w 283 [] l) (w 283 [] l))) (w 257
                [3,5,11,13] l))) (w 191 [3,7,11] (b 191 (w 257 [3,5,13] l) (w 257 [3,5,13] l)))))))))))
              exact run t [71,43,37,19,5,11] [53,47,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h43 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h53 (keepAbsent h47 hY)) (more (y := 71) (more (y := 43) (more (y := 37) (more (y := 19) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 73 [3] (b 73 (w 107 [5] (b 107 (w 127 [] (b 127 (w 191 [3,5,11] (b 191 (w 257 [3,11] (b
                257 (w 383 [3] l) (w 383 [3,7] l))) (w 257 [3,5,11] (b 257 l (w 383 [3,7] l))))) (w 191 [3,5,11] (b 191 (w 257
                [3] l) (w 257 [3,5] l))))) (w 127 [] (b 127 (w 191 [3,5,7,11] (b 191 (w 257 [3,5,11] (b 257 (w 383 [3,7,17] l)
                (w 383 [3,7,17] l))) (w 257 [3,5,11] (b 257 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))) (w 191 [3,5,7,11] (b 191
                (w 257 [3,5] l) (w 257 [3,5] l))))))) (w 107 [5] (b 107 (w 127 [] (b 127 (w 191 [3,11] (b 191 (w 257 [3,11,13]
                l) (w 257 [3,5,11,13] l))) (w 191 [3,11] l))) (w 127 [] (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11,13] l) (w
                257 [3,5,11,13] l))) (w 191 [3,7,11] (b 191 (w 257 [3,5,13] l) (w 257 [3,5,13] l)))))))))))
              exact run t [43,37,19,5,11] [71,53,47,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h43 (keepPresent h37 (keepPresent h19 hX))) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h47 hY))) (more (y := 43) (more (y := 37) (more (y := 19) hN)))
      ·
        by_cases h47 : 47 ∈ P
        ·
          by_cases h53 : 53 ∈ P
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 73 [3] (b 73 (w 127 [3] (b 127 (w 211 [3,5,11] (b 211 (w 283 [3,11] (b 283 (w 421 [3] l)
                (w 421 [3] l))) (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))) (w 211 [3,5,11] (b 211 (w 283 [3] l) (w
                283 [3] l))))) (w 127 [3] (b 127 (w 211 [3,5,11] (b 211 (w 283 [3,11] l) (w 283 [3,11] l))) (w 211 [3,5,11]
                l)))))))
              exact run t [71,53,47,37,19,5,11] [43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h43 hY) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 19) hN)))))
            ·
              by_cases h73 : 73 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 127 [3] (b 127 (w 131 [] (b 131 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 421
                  [3,11] l) (w 421 [3,11] l))) (w 211 [] (b 211 (w 281 [3,11] (b 281 (w 421 [3] l) (w 383 [3] l))) (w 281 [3,11]
                  (b 281 l (w 317 [3] l))))))) (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 263 [3,11] (b 263 (w 421 [3] l) (w 281 []
                  (b 281 (w 421 [3] l) (w 383 [3] l))))) (w 263 [3,11] (b 263 (w 525 [3,7] l) (w 281 [] (b 281 (w 561 [3,7] l) (w
                  317 [3] l))))))) (w 197 [] (b 197 (w 211 [] (b 211 (w 421 [3,11] l) (w 421 [3,11] l))) (w 211 [] (b 211 (w 263
                  [3,11] (b 263 (w 281 [] (b 281 l (w 383 [3] l))) (w 281 [] (b 281 (w 383 [3] l) (w 383 [3,7] l))))) (w 263
                  [3,11] (b 263 (w 281 [] l) (w 281 [] (b 281 l (w 317 [3,7] l))))))))))))) (w 131 [] (b 131 (w 191 [5,11] (b 191
                  (w 211 [] (b 211 (w 421 [3] l) (w 421 [3] l))) (w 211 [] (b 211 (w 281 [3] l) (w 281 [3] l))))) (w 191 [5,11] (b
                  191 (w 211 [] (b 211 (w 263 [3] (b 263 l (w 281 [] l))) (w 263 [3] l))) (w 197 [] (b 197 l (w 211 [] (b 211 (w
                  263 [3] l) (w 263 [3] l))))))))))))))
                exact run t [73,53,47,37,19,5,11] [71,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h73 (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h71 (keepAbsent h43 hY)) (more (y := 73) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 19) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 127 [3] (b 127 (w 131 [] (b 131 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 421
                  [3,5,11] l) (w 421 [3,5,11] l))) (w 211 [] (b 211 (w 281 [3,11,13] l) (w 281 [3,11,13] l))))) (w 191 [3,5,11] (b
                  191 (w 211 [] (b 211 (w 263 [3,11,13] (b 263 l (w 281 [] l))) (w 263 [3,11,13] l))) (w 197 [] (b 197 l (w 211 []
                  (b 211 (w 263 [3,11,13] l) (w 263 [3,11,13] l))))))))) (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11]
                  l))))))))
                exact run t [53,47,37,19,5,11] [73,71,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h53 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h73 (keepAbsent h71 (keepAbsent h43 hY))) (more (y := 53) (more (y := 47) (more (y := 37) (more (y := 19) hN))))
          ·
            by_cases h71 : 71 ∈ P
            ·
              by_cases h73 : 73 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 253 [3,5,11] (w 283 [3,11] l)) (w 253
                  [3,5,11] l))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,5,11] (b 191 (w 281 [3,11] (b 281 (w 283 [] (b 283 (w
                  523 [3,7] l) (w 523 [3,7] l))) (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))))) (w 281 [3,11] (b 281 (w 283 []
                  (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))))) (w 191 [3,5,11] (b
                  191 (w 197 [] (b 197 (w 283 [3,11] l) (w 263 [3,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] l) (w
                  565 [3,7] l))) (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3] l)
                  (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))))))) (w 197 [] (b 197 (w 281 [3,11] l) (w
                  263 [3,5,11] (b 263 (w 281 [] (b 281 l (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 281 [] (b 281 (w
                  283 [] l) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))))))))))) (w 131 [] (b 131 (w 191 [3,5,11] (b 191
                  (w 281 [3] l) (w 281 [3] l))) (w 191 [3,5,11] (b 191 (w 197 [] (b 197 (w 283 [3] l) (w 263 [3] l))) (w 197 [] (b
                  197 (w 281 [3] l) (w 263 [3,5] l))))))))))))))
                exact run t [73,71,47,37,19,5,11] [53,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h73 (keepPresent h71 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX))))) (by decide) (keepAbsent h53 (keepAbsent h43 hY)) (more (y := 73) (more (y := 71) (more (y := 47) (more (y := 37) (more (y := 19) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 253 [3,5,11] l) (w 253 [3,5,11] l))) (w 127
                  [] (b 127 (w 131 [] (b 131 (w 191 [3,11] (b 191 (w 281 [3,11,13] l) (w 281 [3,11,13] l))) (w 191 [3,5,11] (b 191
                  (w 197 [] (b 197 (w 283 [3,11] l) (w 263 [3,11,13] (b 263 l (w 281 [] l))))) (w 197 [] (b 197 (w 281 [3,11,13]
                  l) (w 263 [3,5,11,13] l))))))) (w 131 [] (b 131 (w 191 [3,11] (b 191 (w 281 [3,13] l) (w 281 [3,13] l))) (w 191
                  [3,5,11] (b 191 (w 197 [] (b 197 l (w 263 [3,13] l))) (w 197 [] (b 197 l (w 263 [3,5,13] l))))))))))))))
                exact run t [71,47,37,19,5,11] [73,53,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h71 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h73 (keepAbsent h53 (keepAbsent h43 hY))) (more (y := 71) (more (y := 47) (more (y := 37) (more (y := 19) hN))))
            ·
              by_cases h73 : 73 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [5,11] (b 191 (w 381
                  [3,11] l) (w 281 [3,11] l))) (w 191 [5,11] (b 191 (w 263 [3,11] (b 263 l (w 281 [] l))) (w 197 [] (b 197 (w 393
                  [3,11] l) (w 263 [3,11] l))))))) (w 131 [] (b 131 (w 191 [5,11] (b 191 (w 381 [3] l) (w 281 [3] l))) (w 191
                  [5,11] (b 191 (w 263 [3] l) (w 197 [] (b 197 l (w 263 [3] l))))))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191
                  [5,7,11] (b 191 (w 281 [3,5,11] (b 281 l (w 383 [3,7] l))) (w 281 [3,5,11] l))) (w 191 [5,7,11] (b 191 (w 197 []
                  (b 197 (w 281 [3,11] l) (w 263 [3,5,11] (b 263 (w 281 [] l) (w 281 [] (b 281 l (w 383 [3,7,17] l))))))) (w 197
                  [] (b 197 (w 281 [3,5,11] l) (w 263 [3,5,11] (b 263 l (w 281 [] l))))))))) (w 131 [] (b 131 (w 191 [5,7,11] (b
                  191 (w 281 [3,5] l) (w 281 [3,5] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 281 [3] l) (w 263 [3,5] l))) (w
                  197 [] (b 197 l (w 263 [3,5] l))))))))))))))
                exact run t [73,47,37,19,5,11] [71,53,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h73 (keepPresent h47 (keepPresent h37 (keepPresent h19 hX)))) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h43 hY))) (more (y := 73) (more (y := 47) (more (y := 37) (more (y := 19) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,11] (b 191 (w 381
                  [3,5,11] l) (w 281 [3,11,13] l))) (w 191 [3,5,11] (b 191 (w 263 [3,11,13] l) (w 197 [] (b 197 l (w 263 [3,11,13]
                  l))))))) (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191
                  [3,7,11] (b 191 (w 281 [3,5,11,13] l) (w 281 [3,5,11,13] l))) (w 191 [3,5,7,11] (b 191 (w 197 [] (b 197 (w 281
                  [3,11,13] l) (w 263 [3,5,11,13] l))) (w 197 [] (b 197 (w 281 [3,5,11,13] l) (w 263 [3,5,11,13] l))))))) (w 131
                  [] (b 131 (w 191 [3,7,11] l) (w 191 [3,5,7,11] (b 191 (w 197 [] (b 197 l (w 263 [3,5,13] l))) (w 197 []
                  l))))))))))))
                exact run t [47,37,19,5,11] [73,71,53,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                  (keepPresent h47 (keepPresent h37 (keepPresent h19 hX))) (by decide) (keepAbsent h73 (keepAbsent h71 (keepAbsent h53 (keepAbsent h43 hY)))) (more (y := 47) (more (y := 37) (more (y := 19) hN)))
        ·
          by_cases h53 : 53 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 71 [3,5] (b 71 (w 73 [] (b 73 (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 211 [3,5] (b 211 (w
              283 [3,11] l) (w 283 [3,11] l))) (w 191 [3,5] (b 191 (w 211 [] (b 211 (w 283 [3,11] l) (w 283 [3,11] l))) (w 211
              [] (b 211 (w 263 [3,11] l) (w 263 [3,11] l))))))) (w 131 [] (b 131 (w 211 [3,5] l) (w 191 [3,5] l))))) (w 127
              [3,5] (b 127 (w 131 [] (b 131 (w 211 [3] l) (w 191 [3,5] (b 191 (w 211 [] l) (w 211 [] l))))) (w 131 [] (b 131
              (w 211 [3] l) (w 191 [3,5] l))))))) (w 73 [] (b 73 (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 211 [5] l) (w 211 [5]
              l))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 383 [3,11] l) (w 317 [3,11] l)))
              (w 211 [] l))) (w 191 [5,11] (b 191 (w 197 [] (b 197 l (w 211 [] (b 211 (w 263 [3,11] l) (w 263 [3,11] l))))) (w
              197 [] (b 197 l (w 211 [] (b 211 (w 263 [3,5,11] l) (w 263 [3,5,11] l))))))))) (w 131 [] (b 131 (w 191 [5,11] l)
              (w 191 [5,11] l))))))) (w 107 [3,5] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,11] l) (w
              191 [3,5,11] l))) (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11] l)))))))))))))
            exact run t [53,37,19,5,11] [47,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
              (keepPresent h53 (keepPresent h37 (keepPresent h19 hX))) (by decide) (keepAbsent h47 (keepAbsent h43 hY)) (more (y := 53) (more (y := 37) (more (y := 19) hN)))
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 73 [3,5] (b 73 (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 261 [3,5,11] l)
                (w 191 [3,5] (b 191 (w 283 [3,11] l) (w 263 [3,11] l))))) (w 131 [] (b 131 (w 261 [3,5] l) (w 191 [3,5] l)))))
                (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,5,11] (b 191 (w 283 [3,11] l) (w 283 [3,5,11] l))) (w 191 [3,5,7,11]
                (b 191 (w 197 [] (b 197 (w 283 [3,11] l) (w 263 [3,5,11] l))) (w 197 [] (b 197 l (w 263 [3,5,11] l))))))) (w 131
                [] (b 131 (w 191 [3,5,11] l) (w 191 [3,5,7,11] l))))))) (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w
                261 [3,11] l) (w 191 [3,5] l))) (w 131 [] (b 131 l (w 191 [3,5] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191
                [3,11] l) (w 191 [3,5,7,11] (b 191 (w 197 [] (b 197 l (w 263 [3,5,11,13] l))) (w 197 [] l))))) (w 131 [] (b 131
                (w 191 [3,11] l) (w 191 [3,5,7,11] l)))))))))))
              exact run t [71,37,19,5,11] [53,47,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h37 (keepPresent h19 hX))) (by decide) (keepAbsent h53 (keepAbsent h47 (keepAbsent h43 hY))) (more (y := 71) (more (y := 37) (more (y := 19) hN)))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 73 [3,5] (b 73 (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [5,11] l) (w
                191 [5,11] (b 191 (w 197 [] (b 197 l (w 263 [3,11] l))) (w 197 [] l))))) (w 131 [] (b 131 (w 191 [5,11] l) (w
                191 [5,11] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [5,7,11] (b 191 (w 381 [3,5,7,11,17] l) (w 381
                [3,5,7,11,17] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 l (w 263 [3,5,11] l))) (w 197 [] (b 197 l (w 263
                [3,5,11] l))))))) (w 131 [] (b 131 (w 191 [5,7,11] l) (w 191 [5,7,11] l))))))) (w 107 [3,5] (b 107 (w 127 [] (b
                127 (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11] l))) (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11]
                l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,7,11] l) (w 191 [3,5,7,11] l))) (w 131 [] (b 131 (w 191
                [3,7,11] l) (w 191 [3,5,7,11] l)))))))))))
              exact run t [37,19,5,11] [71,53,47,43,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h37 (keepPresent h19 hX)) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h47 (keepAbsent h43 hY)))) (more (y := 37) (more (y := 19) hN))
    ·
      by_cases h43 : 43 ∈ P
      ·
        by_cases h47 : 47 ∈ P
        ·
          by_cases h53 : 53 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 71 [3] (b 71 (w 127 [3,5] (b 127 (w 151 [3] (b 151 (w 211 [3,11] (b 211 (w 283 [3,11] (b
              283 (w 421 [3,7] l) (w 421 [3,7] l))) (w 283 [3,11] l))) (w 211 [3,11] (b 211 (w 283 [3,11] l) (w 283 [3,11]
              l))))) (w 151 [3] (b 151 (w 211 [3,11] l) (w 211 [3,11] l))))) (w 113 [3,5] (b 113 (w 127 [] (b 127 (w 191
              [3,11] (b 191 (w 211 [] (b 211 (w 421 [3,7,11] l) (w 421 [3,7,11] l))) (w 211 [] (b 211 (w 257 [3,11] l) (w 257
              [3,11] l))))) (w 191 [3,11] l))) (w 127 [] (b 127 (w 151 [11] (b 151 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w
              257 [3,11] (b 257 (w 421 [3,7] l) (w 281 [] (b 281 l (w 383 [3,7] l))))) (w 257 [3,11] (b 257 l (w 281 [] l)))))
              (w 211 [] (b 211 (w 257 [3,11] (b 257 l (w 281 [] l))) (w 257 [3,11] l))))) (w 191 [3,11] (b 191 (w 211 [] (b
              211 (w 227 [] (b 227 (w 421 [3,7,11] l) (w 257 [3,11] (b 257 l (w 281 [] l))))) (w 227 [] (b 227 (w 453 [3,7,11]
              l) (w 257 [3,11] l))))) (w 211 [] (b 211 (w 227 [] (b 227 l (w 257 [3,11] l))) (w 227 [] l))))))) (w 151 [11] (b
              151 (w 191 [3,11] (b 191 (w 211 [] l) (w 211 [] l))) (w 191 [3,11] l)))))))))))
            exact run t [53,47,43,19,5,11] [37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
              (keepPresent h53 (keepPresent h47 (keepPresent h43 (keepPresent h19 hX)))) (by decide) (keepAbsent h37 hY) (more (y := 53) (more (y := 47) (more (y := 43) (more (y := 19) hN))))
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 151 [3] (b 151 (w 283 [3,11] l) (w 283
                [3,11] l))) (w 151 [3] (b 151 (w 283 [3,11] l) (w 283 [3,11] l))))) (w 113 [] (b 113 (w 127 [] (b 127 (w 191
                [3,11] (b 191 (w 257 [3,11] l) (w 257 [3,11] l))) (w 191 [3,11] (b 191 (w 257 [3] l) (w 257 [3] l))))) (w 127 []
                (b 127 (w 151 [3,11] (b 151 (w 191 [3,11] (b 191 (w 257 [3,11] (b 257 (w 281 [] l) (w 281 [] l))) (w 257
                [3,5,11] l))) (w 191 [3,11] (b 191 (w 227 [] (b 227 (w 257 [3,11] l) (w 257 [3,11] l))) (w 227 [5] (b 227 l (w
                257 [3,11] l))))))) (w 151 [3,11] (b 151 (w 191 [3,11] (b 191 (w 257 [3] l) (w 257 [3,5] l))) (w 191 [3,11] (b
                191 (w 227 [] l) (w 227 [5] l))))))))))))))
              exact run t [71,47,43,19,5,11] [53,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h47 (keepPresent h43 (keepPresent h19 hX)))) (by decide) (keepAbsent h53 (keepAbsent h37 hY)) (more (y := 71) (more (y := 47) (more (y := 43) (more (y := 19) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 113 [] (b 113 (w 127 [] (b 127 (w 191 [3,11] (b 191 (w 381
                [3,7,11] l) (w 257 [3,11] l))) (w 191 [3,11] l))) (w 127 [] (b 127 (w 151 [11] (b 151 (w 191 [3,11] (b 191 (w
                257 [3,11] l) (w 257 [3,11] l))) (w 191 [3,11] (b 191 (w 227 [3] l) (w 227 [3] l))))) (w 151 [11] (b 151 (w 191
                [3,11] l) (w 191 [3,11] l))))))) (w 113 [] (b 113 (w 127 [] (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11] l) (w
                257 [3,5,11] l))) (w 191 [3,7,11] l))) (w 127 [] (b 127 (w 151 [11] (b 151 (w 191 [3,7,11] (b 191 (w 257
                [3,5,11] l) (w 257 [3,5,11] l))) (w 191 [3,7,11] (b 191 (w 227 [5] (b 227 l (w 257 [3,11] l))) (w 227 [5] l)))))
                (w 151 [11] (b 151 (w 191 [3,7,11] (b 191 (w 257 [3,5] l) (w 257 [3,5] l))) (w 191 [3,7,11] l))))))))))))
              exact run t [47,43,19,5,11] [71,53,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h47 (keepPresent h43 (keepPresent h19 hX))) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h37 hY))) (more (y := 47) (more (y := 43) (more (y := 19) hN)))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 53 [] (b 53 (w 71 [3] (b 71 (w 113 [3,5] (b 113 (w 127 [] (b 127 (w 211 [3] l) (w 211 [3]
            l))) (w 127 [] (b 127 (w 151 [3] (b 151 (w 191 [3] (b 191 (w 211 [] (b 211 (w 283 [3,11] l) (w 283 [3,11] l)))
            (w 211 [] l))) (w 191 [3] l))) (w 151 [3] l))))) (w 107 [3,5] (b 107 (w 127 [] l) (w 113 [] (b 113 (w 127 [] (b
            127 (w 191 [3,11] l) (w 191 [3,11] l))) (w 127 [] (b 127 (w 151 [11] (b 151 (w 191 [3] l) (w 191 [3] l))) (w 151
            [11] l))))))))) (w 71 [3] (b 71 (w 107 [3,5] (b 107 (w 113 [] (b 113 (w 127 [] l) (w 127 [] (b 127 (w 151 [3] (b
            151 (w 191 [3] l) (w 191 [3] l))) (w 151 [3] l))))) (w 113 [] (b 113 (w 127 [] (b 127 (w 191 [3,11] l) (w 191
            [3,11] l))) (w 127 [] (b 127 (w 151 [3,11] (b 151 (w 191 [3,7] (b 191 (w 257 [3,5,11] l) (w 257 [3,5,11] l))) (w
            191 [3,7] l))) (w 151 [3,11] (b 151 (w 191 [3,7] l) (w 191 [3,7] l))))))))) (w 107 [3,5] (b 107 (w 113 [] (b 113
            (w 127 [] (b 127 (w 191 [3,11] l) (w 191 [3,11] l))) (w 127 [] (b 127 (w 151 [11] (b 151 (w 191 [3] l) (w 191
            [3] l))) (w 151 [11] l))))) (w 113 [] (b 113 (w 127 [] (b 127 (w 191 [3,7,11] l) (w 191 [3,7,11] l))) (w 127 []
            (b 127 (w 151 [11] (b 151 (w 191 [3,7] (b 191 (w 257 [3,5,11] l) (w 257 [3,5,11] l))) (w 191 [3,7] l))) (w 151
            [11] (b 151 (w 191 [3,7] l) (w 191 [3,7] l)))))))))))))))
          exact run t [43,19,5,11] [47,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
            (keepPresent h43 (keepPresent h19 hX)) (by decide) (keepAbsent h47 (keepAbsent h37 hY)) (more (y := 43) (more (y := 19) hN))
      ·
        by_cases h47 : 47 ∈ P
        ·
          by_cases h53 : 53 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 71 [3,5] (b 71 (w 127 [3] (b 127 (w 151 [3] (b 151 (w 211 [5,11] l) (w 211 [5,11] l))) (w
              151 [3] l))) (w 113 [3,5] (b 113 (w 127 [] (b 127 (w 131 [] (b 131 (w 211 [11] l) (w 191 [5,11] l))) (w 131 []
              (b 131 l (w 191 [5,11] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 151 [] (b 151 (w 191 [11] l) (w 191 [11] l)))
              (w 151 [11] (b 151 (w 191 [5,11] l) (w 191 [5,11] l))))) (w 131 [] (b 131 (w 151 [] l) (w 151 [11] l)))))))))))
            exact run t [53,47,19,5,11] [43,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
              (keepPresent h53 (keepPresent h47 (keepPresent h19 hX))) (by decide) (keepAbsent h43 (keepAbsent h37 hY)) (more (y := 53) (more (y := 47) (more (y := 19) hN)))
          ·
            by_cases h71 : 71 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 151 [3] (b 151 (w 283 [3,5,11] l) (w 283
                [3,5,11] l))) (w 151 [3] l))) (w 113 [] (b 113 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,11] l) (w 191
                [3,5,11] l))) (w 131 [] (b 131 (w 191 [3,11] l) (w 191 [3,5,11] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 151
                [3,11] (b 151 (w 191 [11] (b 191 (w 281 [3,11] l) (w 281 [3,11] l))) (w 191 [11] l))) (w 151 [3,11] (b 151 (w
                191 [5,11] (b 191 (w 197 [] (b 197 l (w 263 [3,11] l))) (w 197 [] (b 197 l (w 263 [3,5,11] l))))) (w 191 [5,11]
                l))))) (w 131 [] (b 131 (w 151 [3,11] l) (w 151 [3,11] (b 151 (w 191 [5,11] l) (w 191 [5,11] l))))))))))))))
              exact run t [71,47,19,5,11] [53,43,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h71 (keepPresent h47 (keepPresent h19 hX))) (by decide) (keepAbsent h53 (keepAbsent h43 (keepAbsent h37 hY))) (more (y := 71) (more (y := 47) (more (y := 19) hN)))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 113 [] (b 113 (w 127 [] l) (w 127 [] (b 127 (w 131 [] (b 131
                (w 151 [] (b 151 (w 191 [11] l) (w 191 [11] l))) (w 151 [11] (b 151 (w 191 [5,11] l) (w 191 [5,11] l))))) (w 131
                [] (b 131 l (w 151 [11] l))))))) (w 113 [] (b 113 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [11] l) (w 191
                [5,7,11] l))) (w 131 [] (b 131 (w 191 [11] l) (w 191 [5,7,11] l))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 151
                [11] (b 151 (w 191 [7,11] l) (w 191 [7,11] l))) (w 151 [11] (b 151 (w 191 [5,7,11] (b 191 (w 197 [] (b 197 l (w
                263 [3,5,11] l))) (w 197 [] l))) (w 191 [5,7,11] l))))) (w 131 [] (b 131 (w 151 [11] l) (w 151 [11] (b 151 (w
                191 [5,7,11] l) (w 191 [5,7,11] l))))))))))))))
              exact run t [47,19,5,11] [71,53,43,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
                (keepPresent h47 (keepPresent h19 hX)) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h43 (keepAbsent h37 hY)))) (more (y := 47) (more (y := 19) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 53 [] (b 53 (w 71 [3,5] (b 71 (w 113 [3,5] (b 113 l (w 127 [] l))) (w 107 [3,5] (b 107 l
            (w 113 [] (b 113 (w 127 [] l) (w 127 [] l))))))) (w 71 [3,5] (b 71 (w 107 [3,5] (b 107 (w 113 [] l) (w 113 [] (b
            113 (w 127 [] l) (w 127 [] (b 127 (w 131 [] (b 131 (w 151 [3,11] l) (w 151 [3,11] (b 151 (w 191 [5,7] l) (w 191
            [5,7] l))))) (w 131 [] (b 131 l (w 151 [3,11] l))))))))) (w 107 [3,5] (b 107 (w 113 [] (b 113 l (w 127 [] l)))
            (w 113 [] (b 113 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [7,11] l) (w 191 [5,7,11] l))) (w 131 [] l))) (w 127
            [] (b 127 (w 131 [] (b 131 (w 151 [11] l) (w 151 [11] (b 151 (w 191 [5,7] l) (w 191 [5,7] l))))) (w 131 [] (b
            131 l (w 151 [11] l)))))))))))))))
          exact run t [19,5,11] [47,43,37,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
            (keepPresent h19 hX) (by decide) (keepAbsent h47 (keepAbsent h43 (keepAbsent h37 hY))) (more (y := 19) hN)
  ·
    by_cases h29 : 29 ∈ P
    ·
      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
        (w 25 [3] (w 43 [5] (b 43 (w 47 [] (b 47 (w 53 [] (b 53 (w 105 [3,5] (w 127 [3,5] (b 127 (w 173 [3] l) (w 173
        [3] l)))) (w 71 [3] (b 71 (w 127 [3,5] (b 127 (w 173 [3,11] (b 173 l (w 191 [11] l))) (w 173 [3,11] l))) (w 107
        [3,5] (b 107 (w 127 [5] l) (w 127 [5] (b 127 (w 173 [3,7,11] l) (w 173 [3,7,11] l))))))))) (w 53 [] (b 53 (w 71
        [3] (b 71 (w 127 [3,5] l) (w 127 [3,5] l))) (w 71 [3] (b 71 (w 107 [5] (b 107 l (w 127 [5] l))) (w 107 [5] (b
        107 l (w 127 [5] l))))))))) (w 47 [] (b 47 (w 53 [] (b 53 (w 105 [3,5] (w 127 [3,5] l)) (w 71 [3,5] (b 71 (w 127
        [3,5] l) (w 107 [3,5] (b 107 l (w 127 [5] l))))))) (w 53 [] (b 53 (w 71 [3,5] (b 71 (w 127 [3,5] l) (w 127 [3,5]
        l))) (w 71 [3,5] (b 71 (w 107 [3,5] l) (w 107 [3,5] (b 107 l (w 127 [5] l))))))))))))
      exact run t [29,5,11] [19,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
        (keepPresent h29 hX) (by decide) (keepAbsent h19 hY) (more (y := 29) hN)
    ·
      by_cases h43 : 43 ∈ P
      ·
        by_cases h47 : 47 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 59 [] (b 59 (w 117 [3,5] l) (w 71 [3] (b 71 (w 79 [] (b 79 (w 127 [3,5]
            l) (w 127 [3,5] l))) (w 79 [] (b 79 (w 127 [3,5] l) (w 89 [5] (b 89 (w 127 [3] l) (w 127 [3,5,7] l))))))))) (w
            59 [] (b 59 (w 71 [3] (b 71 (w 127 [3,5] l) (w 107 [3,5] (b 107 l (w 127 [3] (b 127 (w 191 [3,7,11] l) (w 191
            [3,7,11] l))))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [3,5] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 157 [3,11]
            (b 157 (w 191 [3,11] l) (w 191 [3,11] l))) (w 157 [3,11] l))))) (w 89 [5] (b 89 (w 127 [3,5] l) (w 107 [3,5] (b
            107 l (w 127 [7] l))))))) (w 79 [] (b 79 (w 107 [3,5] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 157 [11] (b 157 (w
            191 [3,7,11] l) (w 191 [3,7,11] l))) (w 157 [11] l))))) (w 89 [5] (b 89 (w 107 [3,5] (b 107 l (w 127 [] l))) (w
            107 [3,5] (b 107 (w 127 [7] l) (w 127 [7] l)))))))))))))))
          exact run t [47,43,5,11] [29,19,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
            (keepPresent h47 (keepPresent h43 hX)) (by decide) (keepAbsent h29 (keepAbsent h19 hY)) (more (y := 47) (more (y := 43) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [3,5] (w 53 [] (b 53 (w 59 [] (b 59 (w 71 [3] (b 71 (w 127 [3,5] l) (w 127 [3,5] l))) (w 71 [3]
            (b 71 (w 79 [] (b 79 (w 127 [3,5] l) (w 127 [3,5,7] l))) (w 79 [] (b 79 (w 107 [3,5] (b 107 l (w 127 [] l))) (w
            89 [5] (b 89 l (w 107 [3,5] l))))))))) (w 59 [] (b 59 (w 71 [3] (b 71 (w 107 [5] (b 107 l (w 127 [3] l))) (w 107
            [5] (b 107 l (w 127 [3] l))))) (w 71 [3] (b 71 (w 79 [] (b 79 (w 107 [5] (b 107 l (w 127 [] l))) (w 89 [5] (b 89
            (w 127 [5] l) (w 107 [5] (b 107 l (w 127 [7] l))))))) (w 79 [] (b 79 (w 107 [5] (b 107 l (w 127 [] l))) (w 89
            [5] (b 89 (w 107 [5] l) (w 107 [5] (b 107 l (w 127 [7] l)))))))))))))))
          exact run t [43,5,11] [47,29,19,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
            (keepPresent h43 hX) (by decide) (keepAbsent h47 (keepAbsent h29 (keepAbsent h19 hY))) (more (y := 43) hN)
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 47 [3,5] (b 47 (w 53 [] (b 53 (w 59 [] (b 59 (w 117 [3,5] l) (w 71 [3,5] (b 71 (w 79 [] (b 79 (w
          127 [3] l) (w 109 [3] l))) (w 79 [] (b 79 (w 127 [3,5] l) (w 89 [3] (b 89 l (w 109 [3,5] l))))))))) (w 59 [] (b
          59 (w 71 [3,5] (b 71 (w 127 [3,5] l) (w 107 [3,5] (b 107 l (w 127 [3] l))))) (w 71 [3,5] (b 71 (w 79 [] (b 79 (w
          107 [3,5] (b 107 l (w 127 [] l))) (w 89 [3] (b 89 (w 127 [3,5] l) (w 107 [3,5] (b 107 l (w 109 [] l))))))) (w 79
          [] (b 79 (w 107 [3,5] (b 107 l (w 127 [] l))) (w 89 [3] (b 89 (w 107 [3,5] l) (w 107 [3,5] (b 107 l (w 109 [] (b
          109 l (w 127 [7] l))))))))))))))) (w 53 [] (b 53 (w 59 [] (b 59 (w 71 [3,5] (b 71 (w 127 [3] l) (w 127 [3,5]
          l))) (w 71 [3,5] (b 71 (w 79 [] (b 79 (w 127 [3,5] l) (w 109 [3,5] l))) (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [3]
          l))))))) (w 59 [] (b 59 (w 71 [3,5] (b 71 (w 107 [3,5] l) (w 107 [3,5] l))) (w 71 [3,5] (b 71 (w 79 [] (b 79 (w
          107 [3,5] l) (w 89 [3] (b 89 l (w 107 [5] l))))) (w 79 [] (b 79 (w 107 [3,5] l) (w 89 [3] (b 89 l (w 107 [5]
          l))))))))))))))
        exact run t [5,11] [43,29,19,7,17,67,83,331,661,23,31] 13 (by decide +kernel)
          hX (by decide) (keepAbsent h43 (keepAbsent h29 (keepAbsent h19 hY))) hN

-- e13_no43 uses 45 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e13_no43 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*32768*∏ p ∈ P, (p+1) = 2^(m+1)*19683*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(9+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([5,7,13,17,19,103,617,398581,23,31,43] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 11 → p ∈ ([] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 9) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 11 → p ∈ X) : ∀ p ∈ P, p < 11 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h11 : 11 ∈ P
  ·
    by_cases h47 : 47 ∈ P
    ·
      by_cases h53 : 53 ∈ P
      ·
        by_cases h71 : 71 ∈ P
        ·
          by_cases h127 : 127 ∈ P
          ·
            by_cases h131 : 131 ∈ P
            ·
              by_cases h191 : 191 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 211 [11] (b 211 (w 283 [3,11] (b 283 (w 421 [3] (b 421 (w 523 [3,7]
                  (b 523 (w 751 [5] (b 751 (w 1501 [3,5,7,29] (w 3001 [3,19,23,31] l)) (w 1501 [3,5,7,29] (w 3001 [3,23,31] l))))
                  (w 751 [5] (b 751 (w 1501 [3,5,7,29] (w 3001 [3,5,19,23,31] l)) (w 1501 [3,5,7,29] l))))) (w 523 [3,7] (b 523 (w
                  751 [5] (b 751 (w 1501 [3,5,7] (w 3001 [3,7,19,23,31] l)) (w 1501 [3,5,7] l))) (w 751 [5] (b 751 (w 1501 [3,5,7]
                  l) (w 1501 [3,5,7] l))))))) (w 421 [3] (b 421 (w 523 [3,7] (b 523 (w 751 [3] (b 751 (w 1501 [3,5,7,29] l) (w
                  1501 [3,5,7,29] l))) (w 751 [3] (b 751 (w 1501 [3,5,7,29] l) (w 1501 [3,5,7,29] l))))) (w 523 [3,7] (b 523 (w
                  751 [3] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 751 [3] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7]
                  l))))))))) (w 283 [3,11] (b 283 (w 523 [3,7] (b 523 (w 751 [5] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w
                  751 [5] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))))) (w 523 [3,7] (b 523 (w 751 [3] (b 751 (w 1501 [3,5,7]
                  l) (w 1501 [3,5,7] l))) (w 751 [3] l)))))))))))
                exact run t [191,131,127,71,53,47,11] [5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h191 (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))))) (by decide) hY (more (y := 191) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))))
              ·
                by_cases h211 : 211 ∈ P
                ·
                  by_cases h281 : 281 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 283 [3,11] (b 283 (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 1045
                      [3,5,29] (w 1123 [5] (b 1123 (w 2245 [3,23] l) (w 2245 [3,23] l)))) (w 1045 [3,5,29] (w 1123 [3] l)))) (w 523
                      [3,7] (b 523 (w 1045 [3,5] l) (w 1045 [3,5] l))))) (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 1045 [3,5,29] l) (w
                      1045 [3,5,29] l))) (w 523 [3,7] (b 523 (w 1045 [3,5] l) (w 1045 [3,5] l)))))))))))
                    exact run t [281,211,131,127,71,53,47,11] [191,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h281 (keepPresent h211 (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))))) (by decide) (keepAbsent h191 hY) (more (y := 281) (more (y := 211) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))))
                  ·
                    by_cases h283 : 283 ∈ P
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 321 [3,11] (w 383 [3] (b 383 (w 421 [] (b 421 (w 523 [3,7] (b 523
                        (w 751 [5] (b 751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w 751 [5] (b 751 (w 1501 [3,5,29] l) (w 1501
                        [3,5,29] l))))) (w 523 [3,7] (b 523 (w 751 [5] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l))) (w 751 [5] (b 751 (w
                        1501 [3,5] l) (w 1501 [3,5] l))))))) (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5,29] l)
                        (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19,29] l) (w 1521 [3,5,13,19,29] l))) (w 761 [] (b 761 (w 1521
                        [3,5,29] l) (w 1521 [3,5,7,13,29] l))))))) (w 563 [] (b 563 (w 1125 [3,5,29] l) (w 751 [5] (b 751 (w 761 [] (b
                        761 (w 1521 [3,19,29] l) (w 1521 [3,5,13,19,29] l))) (w 761 [] (b 761 (w 1521 [3,29] l) (w 1521 [3,5,7,13,29]
                        l))))))))) (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5] l) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521
                        [3,5,19] l) (w 1521 [3,5,13,19] l))) (w 761 [] (b 761 (w 1521 [3,5] l) (w 1521 [3,5,7,13] l))))))) (w 563 [] (b
                        563 (w 1125 [3,5] l) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,19] l) (w 1521 [3,5,13,19] l))) (w 761 [] (b
                        761 (w 1521 [3] l) (w 1521 [3,5,7,13] l))))))))))))))))))
                      exact run t [283,211,131,127,71,53,47,11] [281,191,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h283 (keepPresent h211 (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))))) (by decide) (keepAbsent h281 (keepAbsent h191 hY)) (more (y := 283) (more (y := 211) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))))
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 321 [3,11] (w 383 [3] (b 383 (w 421 [] (b 421 (w 523 [3,7] (b 523
                        (w 751 [3] (b 751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w 751 [3] (b 751 (w 1501 [3,5,29] l) (w 1501
                        [3,5,29] l))))) (w 523 [3,7] (b 523 (w 751 [3] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l))) (w 751 [3] (b 751 (w
                        1501 [3,5] l) (w 1501 [3,5] l))))))) (w 421 [] (b 421 (w 523 [3,5,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5,29] l)
                        (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19,29] l) (w 1521 [3,5,13,19,23,29] l))) (w 761 [] (b 761 (w
                        1521 [3,5,29] l) (w 1521 [3,5,7,13,23,29] l))))))) (w 563 [] (b 563 (w 1125 [3,5,29] l) (w 751 [3] (b 751 (w 761
                        [] (b 761 (w 1521 [3,5,19,29] l) (w 1521 [3,5,13,19,23,29] l))) (w 761 [] (b 761 l (w 1521 [3,5,7,13,23,29]
                        l))))))))) (w 523 [3,5,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521
                        [3,5,19] l) (w 1521 [3,5,13,19,23] l))) (w 761 [] (b 761 l (w 1521 [3,5,7,13,23] l))))))) (w 563 [] (b 563 (w
                        1125 [3,5] l) (w 751 [3] l))))))))))))))
                      exact run t [211,131,127,71,53,47,11] [283,281,191,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h211 (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))))) (by decide) (keepAbsent h283 (keepAbsent h281 (keepAbsent h191 hY))) (more (y := 211) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 281 [3,11] (b 281 (w 283 [] (b 283 (w 523 [3,7] (b 523 (w 1045
                    [3,5,7] l) (w 1045 [3,5,7] l))) (w 523 [3,7] (b 523 (w 1045 [3,5,7] l) (w 1045 [3,5,7] l))))) (w 283 [] (b 283
                    (w 317 [] (b 317 (w 523 [3,7] (b 523 (w 751 [3,5] l) (w 751 [3,5] l))) (w 383 [3] (b 383 (w 523 [3,7] (b 523 (w
                    751 [5] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 751 [5] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7]
                    l))))) (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5,7] l) (w 751 [5] l))) (w 563 [] (b 563 (w 1125 [3,5,7]
                    l) (w 751 [5] l))))))))) (w 317 [] (b 317 (w 523 [3,7] (b 523 (w 751 [3] l) (w 751 [3] l))) (w 383 [3] (b 383 (w
                    523 [3,7] (b 523 (w 751 [3] l) (w 751 [3] l))) (w 523 [3,5,7] (b 523 (w 563 [] (b 563 (w 1125 [3,5,7] l) (w 751
                    [3,5] l))) (w 563 [] (b 563 l (w 751 [3,5] l)))))))))))))))))
                  exact run t [131,127,71,53,47,11] [211,191,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h211 (keepAbsent h191 hY)) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
            ·
              by_cases h191 : 191 ∈ P
              ·
                by_cases h211 : 211 ∈ P
                ·
                  by_cases h263 : 263 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 283 [3,11] (b 283 (w 421 [3] (b 421 (w 751 [3,5,7] (b 751 (w 1051
                      [3,5,7,29] (b 1051 (w 2101 [3,19,23] l) (w 2101 [3,19,23] l))) (w 1051 [3,5,7,29] (b 1051 (w 2101 [3,23] l) (w
                      2101 [3,23] l))))) (w 751 [3,5,7] (b 751 (w 1051 [3,5,7] l) (w 1051 [3,5,7] l))))) (w 421 [3] (b 421 (w 751
                      [3,7] (b 751 (w 1051 [3,5,7,29] l) (w 1051 [3,5,7,29] l))) (w 751 [3,7] (b 751 (w 1051 [3,5,7] l) (w 1051
                      [3,5,7] l)))))))))))
                    exact run t [263,211,191,127,71,53,47,11] [131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h263 (keepPresent h211 (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))))) (by decide) (keepAbsent h131 hY) (more (y := 263) (more (y := 211) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [3] (w 81 [3,5] (w 161 [3,5] (w 281 [3,5,11] (b 281 (w 283 [] (b 283 (w 421 [3] (b 421 (w 841
                      [3,5,7,19] (w 1123 [3,5,29] l)) (w 841 [3,5,7,19] (w 1123 [3,5] l)))) (w 421 [3] (b 421 (w 841 [3,7,19] (w 1123
                      [3,5,29] l)) (w 841 [3,7,19] l))))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [3,5,7,19] (b 751
                      (w 1501 [3,5,7,29] l) (w 1033 [3,5,7,29] (b 1033 (w 1531 [3] l) (w 1531 [3] l))))) (w 751 [3,5,7,19] (b 751 (w
                      1501 [3,5,7] l) (w 1033 [3,5,7] l))))) (w 421 [] (b 421 (w 563 [3,7,17] (b 563 (w 1125 [3,5,7,19,29] l) (w 751
                      [5,19] (b 751 (w 761 [] (b 761 (w 1521 [3,7,19,29] l) (w 1521 [3,5,7,13,19,29] l))) (w 761 [] (b 761 (w 1033
                      [3,7,29] l) (w 1033 [3,5,7,13,29] l))))))) (w 563 [3,7,17] (b 563 (w 1125 [3,5,7,19] l) (w 751 [5,19] (b 751 (w
                      761 [] (b 761 (w 1521 [3,7,19] l) (w 1521 [3,5,7,13,19] l))) (w 761 [] (b 761 (w 1033 [3,7] l) (w 1033
                      [3,5,7,13] l))))))))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [3,7,19] (b 751 (w 1501 [3,5,7,29] l) (w 1033
                      [3,5,7,29] l))) (w 751 [3,7,19] (b 751 (w 1501 [3,5,7] l) (w 1033 [3,5,7] l))))) (w 421 [] (b 421 (w 563
                      [3,5,7,17] (b 563 (w 1125 [3,5,7,19,29] l) (w 751 [3,19] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19,29] l) (w
                      1521 [3,5,7,13,19,23,29] l))) (w 761 [] (b 761 l (w 1033 [3,5,7,13,23,29] l))))))) (w 563 [3,5,7,17] (b 563 (w
                      1125 [3,5,7,19] l) (w 751 [3,19] l)))))))))))))))
                    exact run t [211,191,127,71,53,47,11] [263,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h211 (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))))) (by decide) (keepAbsent h263 (keepAbsent h131 hY)) (more (y := 211) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [3] (w 81 [3,5] (w 161 [3,5] (w 263 [3,5,11] (b 263 (w 283 [] (b 283 (w 565 [3,7] (w 751 [5] l))
                    (w 565 [3,7] (w 751 [3] l)))) (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] (w 1123 [3,5,7,19] l)) (w 565 [3,7]
                    (w 1123 [3,5,7,19] l)))) (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] (w 751 [3,19] l)) (w 383 [3] (b 383 (w
                    751 [3,5,7,19] (b 751 (w 1501 [3,5,7] l) (w 1033 [3,5,7] l))) (w 563 [3,7,17] (b 563 (w 1125 [3,5,7,19] l) (w
                    751 [5,19] l))))))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] (b 383 (w 751 [3,7,19] l) (w 563 [3,5,7,17] (b
                    563 (w 1125 [3,5,7,19] l) (w 751 [3,5,19] l)))))))))))))))))
                  exact run t [191,127,71,53,47,11] [211,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h211 (keepAbsent h131 hY)) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
              ·
                by_cases h197 : 197 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 211 [11] (b 211 (w 283 [3,11] (b 283 (w 421 [3] (b 421 (w 751 [3,5,7]
                    l) (w 751 [3,5,7] l))) (w 421 [3] (b 421 (w 751 [3,7] l) (w 751 [3,7] l))))) (w 283 [3,11] (b 283 (w 565 [3,7]
                    l) (w 565 [3,7] l)))))))))
                  exact run t [197,127,71,53,47,11] [191,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h197 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h191 (keepAbsent h131 hY)) (more (y := 197) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
                ·
                  by_cases h211 : 211 ∈ P
                  ·
                    by_cases h263 : 263 ∈ P
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 281 [3,11] (b 281 (w 283 [] (b 283 (w 421 [] (b 421 (w 841 [3,5,7]
                        l) (w 841 [3,5,7] l))) (w 421 [] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))))) (w 283 [] (b 283 (w 383 [3] (b 383
                        (w 421 [] (b 421 (w 751 [3,5,7] (b 751 (w 1051 [3,5,29] l) (w 1051 [3,5,29] l))) (w 751 [3,5,7] (b 751 (w 1051
                        [3,5] l) (w 1051 [3,5] l))))) (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 1051 [3,5,29] l) (w 751 [5] (b 751 (w 761
                        [] (b 761 (w 1051 [3,29] l) (w 1051 [3,5,13,29] l))) (w 761 [] (b 761 l (w 1051 [3,5,13,29] l))))))) (w 563
                        [3,7] (b 563 (w 1051 [3,5] l) (w 751 [5] l))))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [3,7] l) (w 751
                        [3,7] l))) (w 421 [] (b 421 (w 563 [3,5,7] (b 563 (w 1051 [3,5,29] l) (w 751 [3] l))) (w 563 [3,5,7] (b 563 (w
                        1051 [3,5] l) (w 751 [3] l)))))))))))))))
                      exact run t [263,211,127,71,53,47,11] [197,191,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h263 (keepPresent h211 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))))) (by decide) (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 hY))) (more (y := 263) (more (y := 211) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))))
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 281 [3,5,11] (b 281 (w 283 [] (b 283 (w 383 [3] (b 383 (w
                        421 [] (b 421 (w 841 [3,5,7,19] (w 1123 [3,5,29] l)) (w 841 [3,5,7,19] l))) (w 421 [] (b 421 (w 761
                        [3,5,7,17,19] (b 761 l (w 1123 [3,5,13,29] l))) (w 761 [3,5,7,17,19] l))))) (w 383 [3] (b 383 (w 421 [] (b 421
                        (w 841 [3,7,19] l) (w 841 [3,7,19] l))) (w 421 [] (b 421 (w 761 [3,5,7,17,19] l) (w 761 [3,5,7,17,19] l)))))))
                        (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,7,17] (b 563 (w 1125 [3,5,19,29] l) (w 751
                        [5,19] (b 751 (w 761 [] (b 761 (w 1521 [3,19,29] l) (w 1521 [3,5,13,19,29] l))) (w 761 [] (b 761 (w 1033 [3,29]
                        l) (w 1033 [3,5,13,29] l))))))) (w 563 [3,7,17] (b 563 (w 1125 [3,5,19] l) (w 751 [5,19] l))))) (w 421 [5] (b
                        421 (w 563 [3,7,17] (b 563 (w 761 [5,19] l) (w 751 [5,19] l))) (w 563 [3,7,17] (b 563 (w 761 [5,19] l) (w 751
                        [5,19] l))))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,5,7,17] (b 563 (w 1125 [3,5,19,29] l) (w 751
                        [3,19] l))) (w 563 [3,5,7,17] (b 563 (w 1125 [3,5,19] l) (w 751 [3,19] l))))) (w 421 [5] (b 421 (w 563
                        [3,5,7,17] (b 563 (w 761 [3,19] l) (w 751 [3,5,19] l))) (w 563 [3,5,7,17] (b 563 (w 761 [3,19] l) (w 751
                        [3,5,19] l)))))))))))))))
                      exact run t [211,127,71,53,47,11] [263,197,191,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h211 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h263 (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 hY)))) (more (y := 211) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      565 [3,7] (w 1051 [3,5,7] l)) (w 565 [3,7] l))) (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l) (w 383 [3]
                      (b 383 (w 751 [3,5,7] l) (w 563 [3,7] (b 563 l (w 751 [5] l))))))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3]
                      (b 383 (w 751 [3,7] l) (w 563 [3,5,7] l))))))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 317 [] (b 317 (w 633
                      [3,5,7] l) (w 383 [3] (b 383 (w 765 [3,5,7,19] l) (w 761 [3,5,7,17,19] l))))) (w 317 [] (b 317 (w 633 [3,7] l)
                      (w 383 [3] (b 383 (w 765 [3,7,19] l) (w 761 [3,5,7,17,19] l))))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [3]
                      (b 383 (w 751 [3,5,7,19] l) (w 563 [3,7,17] (b 563 l (w 751 [3,5,19] l))))) (w 383 [3] (b 383 (w 563 [3,7,17] (b
                      563 (w 1125 [3,5,7,19] l) (w 751 [5,19] l))) (w 563 [3,5,7,17] (b 563 l (w 751 [5,19] l))))))) (w 317 [7] (b 317
                      (w 383 [3] (b 383 (w 751 [3,7,19] l) (w 563 [3,5,7,17] l))) (w 383 [3] (b 383 (w 563 [3,5,7,17] l) (w 563
                      [3,5,7,17] l)))))))))))))))
                    exact run t [127,71,53,47,11] [211,197,191,131,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h211 (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 hY)))) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
          ·
            by_cases h131 : 131 ∈ P
            ·
              by_cases h191 : 191 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 211 [11] (b 211 (w 283 [3] (b 283 (w 421 [3] (b 421 (w 523 [7] (b 523
                  (w 751 [5] (b 751 (w 1501 [3,5,7,29] l) (w 1501 [3,5,7,29] l))) (w 751 [5] l))) (w 523 [7] (b 523 (w 751 [5] l)
                  (w 751 [5] l))))) (w 421 [3] (b 421 (w 523 [7] (b 523 (w 751 [3] l) (w 751 [3] l))) (w 523 [7] (b 523 (w 751 [3]
                  l) (w 751 [3] l))))))) (w 283 [3] (b 283 (w 523 [3,7] (b 523 (w 751 [5] l) (w 751 [5] l))) (w 523 [3,7]
                  l)))))))))
                exact run t [191,131,71,53,47,11] [127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h191 (keepPresent h131 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h127 hY) (more (y := 191) (more (y := 131) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 211 [11] (b 211 (w 281 [3] (b 281 (w 283 [] (b 283 (w 421 [] (b 421
                  (w 523 [7] (b 523 (w 1045 [3,5,29] l) (w 1045 [3,5,29] l))) (w 523 [7] l))) (w 421 [] (b 421 (w 523 [7] l) (w
                  523 [7] l))))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 [] (b 421 (w 523 [7] (b 523 (w 751 [5] l) (w 751 [5]
                  l))) (w 523 [7] (b 523 (w 751 [5] l) (w 751 [5] l))))) (w 421 [] (b 421 (w 523 [7] (b 523 (w 563 [] (b 563 (w
                  1125 [3,5,29] l) (w 751 [5] l))) (w 563 [] (b 563 l (w 751 [5] l))))) (w 523 [7] l))))) (w 383 [3] (b 383 (w 421
                  [] (b 421 (w 523 [7] (b 523 (w 751 [3] l) (w 751 [3] l))) (w 523 [7] l))) (w 421 [] (b 421 (w 523 [5,7] l) (w
                  523 [5,7] l))))))))) (w 281 [3] (b 281 (w 283 [] (b 283 (w 523 [3,7] l) (w 523 [3,7] l))) (w 283 [] (b 283 (w
                  317 [] (b 317 (w 523 [3,7] l) (w 383 [3] (b 383 (w 523 [3,7] l) (w 523 [3,7] l))))) (w 317 [] (b 317 (w 523
                  [3,7] l) (w 383 [3] (b 383 (w 523 [3,7] l) (w 523 [3,5,7] l)))))))))))))))
                exact run t [131,71,53,47,11] [191,127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h131 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h191 (keepAbsent h127 hY)) (more (y := 131) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
            ·
              by_cases h191 : 191 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [3] (w 81 [3,5] (w 161 [3,5] (w 211 [5,11] (b 211 (w 263 [3] (b 263 (w 283 [] (b 283 (w 421 [3]
                  (b 421 (w 751 [3,5,7] l) (w 751 [3,5,7] l))) (w 421 [3] (b 421 (w 751 [3,7] l) (w 751 [3,7] l))))) (w 281 [] (b
                  281 (w 283 [] (b 283 (w 421 [3] (b 421 (w 841 [3,5,7,19] l) (w 841 [3,5,7,19] l))) (w 421 [3] (b 421 (w 841
                  [3,7,19] l) (w 841 [3,7,19] l))))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [5,7,19] l) (w 751
                  [5,7,19] l))) (w 421 [] (b 421 (w 563 [7,17] (b 563 l (w 751 [5,19] l))) (w 563 [7,17] l))))) (w 383 [3] (b 383
                  (w 421 [] (b 421 (w 751 [3,7,19] l) (w 751 [3,7,19] l))) (w 421 [] (b 421 (w 563 [5,7,17] l) (w 563 [5,7,17]
                  l))))))))))) (w 263 [3] (b 263 (w 283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))) (w 281 [] (b 281 (w 283 [] (b
                  283 (w 565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l) (w 383 [3] (b 383 (w
                  751 [3,5,7,19] l) (w 563 [3,7,17] l))))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] (b 383 (w 751 [3,7,19] l)
                  (w 563 [3,5,7,17] l)))))))))))))))))
                exact run t [191,71,53,47,11] [131,127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h191 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h131 (keepAbsent h127 hY)) (more (y := 191) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
              ·
                by_cases h197 : 197 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3] (w 211 [11] (b 211 (w 283 [3] (b 283 (w 421 [3] l) (w 421 [3] l))) (w
                    283 [3] (b 283 (w 565 [3,7] l) (w 565 [3,7] l)))))))))
                  exact run t [197,71,53,47,11] [191,131,127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h197 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h191 (keepAbsent h131 (keepAbsent h127 hY))) (more (y := 197) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
                ·
                  by_cases h211 : 211 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      421 [] (b 421 (w 841 [3,5,7] l) (w 841 [3,5,7] l))) (w 421 [] l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 []
                      (b 421 (w 751 [3,5,7] l) (w 751 [3,5,7] l))) (w 421 [] (b 421 (w 563 [3,7] l) (w 563 [3,7] l))))) (w 383 [3] (b
                      383 (w 421 [] (b 421 (w 751 [3,7] l) (w 751 [3,7] l))) (w 421 [] l))))))) (w 281 [] (b 281 (w 283 [] (b 283 (w
                      383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,5,7,19] l) (w 841 [3,5,7,19] l))) (w 421 [] (b 421 (w 841
                      [3,5,7,13,17,19] l) (w 841 [3,5,7,13,17,19] l))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,7,19] l) (w 841
                      [3,7,19] l))) (w 421 [] l))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [7,17] l) (w 563
                      [7,17] l))) (w 421 [5] (b 421 (w 563 [7,17] l) (w 563 [7,17] l))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563
                      [5,7,17] l) (w 563 [5,7,17] l))) (w 421 [5] (b 421 (w 563 [5,7,17] l) (w 563 [5,7,17] l)))))))))))))))
                    exact run t [211,71,53,47,11] [197,191,131,127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h211 (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 (keepAbsent h127 hY)))) (more (y := 211) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w
                      565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l) (w 383 [3] (b 383 (w 751
                      [3,5,7] l) (w 563 [3,7] l))))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] l))))))) (w 281 [] (b 281 (w 283 []
                      (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l) (w 383 [3] (b 383 (w 765 [3,5,7,19] l) (w 765 [3,5,7,17,19] l))))) (w
                      317 [] (b 317 (w 633 [3,7] l) (w 383 [3] l))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [3] (b 383 (w 751
                      [3,5,7,19] l) (w 563 [7,17] l))) (w 383 [3] (b 383 (w 563 [3,7,17] l) (w 563 [3,5,7,17] l))))) (w 317 [7] (b 317
                      (w 383 [3] l) (w 383 [3] l)))))))))))))
                    exact run t [71,53,47,11] [211,197,191,131,127,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h71 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h211 (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 (keepAbsent h127 hY))))) (more (y := 71) (more (y := 53) (more (y := 47) (more (y := 11) hN))))
        ·
          by_cases h107 : 107 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3] (w 81 [3,5] (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 211 [11] (b 211 (w 421 [3,11] (b 421 (w
              523 [3,7] (b 523 (w 751 [] l) (w 751 [] l))) (w 523 [3,7] l))) (w 421 [3,11] (w 523 [3,7] l)))) (w 191 [5,11] (b
              191 (w 211 [] (b 211 (w 421 [3,11] (b 421 (w 751 [3,7,19] l) (w 751 [3,7,19] l))) (w 421 [3,11] (w 751 [3,7,19]
              l)))) (w 211 [] (b 211 (w 263 [3,11] (b 263 (w 421 [3] (b 421 (w 751 [3,7] l) (w 751 [3,7] l))) (w 281 [] (b 281
              (w 421 [3] (b 421 (w 841 [3,7,19] l) (w 841 [3,7,19] l))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 751 [3,7,19] l)
              (w 751 [3,7,19] l))) (w 421 [] (b 421 (w 563 [3,7,17] l) (w 563 [3,7,17] l))))))))) (w 263 [3,11] (b 263 (w 525
              [3,7] l) (w 281 [] (b 281 (w 561 [3,7] l) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] (b 383 (w 751 [3,7,19] l)
              (w 563 [3,7,17] l))))))))))))))) (w 131 [] (b 131 (w 211 [11] (b 211 (w 421 [3] l) (w 421 [3] l))) (w 191 [5,11]
              (b 191 (w 211 [] (b 211 (w 421 [3] l) (w 421 [3] l))) (w 211 [] (b 211 (w 263 [3] (b 263 (w 421 [3] l) (w 281 []
              (b 281 (w 421 [3] l) (w 383 [3] l))))) (w 263 [3] (b 263 (w 525 [3,7] l) (w 281 [] (b 281 l (w 317 []
              l))))))))))))))))
            exact run t [107,53,47,11] [71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h107 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h71 hY) (more (y := 107) (more (y := 53) (more (y := 47) (more (y := 11) hN))))
          ·
            by_cases h127 : 127 ∈ P
            ·
              by_cases h131 : 131 ∈ P
              ·
                by_cases h191 : 191 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 211 [11] (b 211 (w 281 [3,11] (b 281 (w 383 [3] (b 383 (w 421
                    [] (b 421 (w 523 [3,7] (b 523 (w 1045 [3,5,7,29] l) (w 1045 [3,5,7,29] l))) (w 523 [3,7] (b 523 (w 1045 [3,5,7]
                    l) (w 1045 [3,5,7] l))))) (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 761 [3] l) (w 761 [3] l))) (w 523 [3,7] (b 523
                    (w 761 [3] l) (w 761 [3] l))))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 563 [] (b 563 (w
                    1125 [3,5,7,29] l) (w 751 [] l))) (w 563 [] (b 563 (w 1125 [3,5,7,29] l) (w 751 [] l))))) (w 523 [3,7] (b 523 (w
                    563 [] (b 563 (w 1125 [3,5,7] l) (w 751 [] l))) (w 563 [] (b 563 (w 1125 [3,5,7] l) (w 751 [] l))))))) (w 421 []
                    (b 421 (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 761 [] l) (w 751 [5] l))) (w 563 [] (b 563 (w 761 [] l) (w 751
                    [5] l))))) (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 761 [] l) (w 751 [5] l))) (w 563 [] (b 563 l (w 751 [5]
                    l))))))))))) (w 281 [3,11] (b 281 (w 317 [] (b 317 (w 523 [3,7] l) (w 383 [3] (b 383 (w 523 [3,7] (b 523 (w 1045
                    [3,5,7] l) (w 1045 [3,5,7] l))) (w 523 [3,7] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 523 [3,7] (b 523 (w
                    751 [3] l) (w 751 [3] l))) (w 523 [3,7] l))) (w 383 [3] (b 383 (w 523 [3,7] (b 523 (w 563 [] (b 563 l (w 751 [5]
                    l))) (w 563 [] l))) (w 523 [3,7] l)))))))))))))
                  exact run t [191,131,127,53,47,11] [107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h191 (keepPresent h131 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h107 (keepAbsent h71 hY)) (more (y := 191) (more (y := 131) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 211 [11] (b 211 (w 281 [3,5,11] (b 281 (w 383 [7] (b 383 (w 421
                    [] (b 421 (w 523 [3,7] (b 523 (w 761 [3] l) (w 761 [3] l))) (w 523 [3,7] (b 523 (w 761 [3] l) (w 761 [3] l)))))
                    (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 761 [3,5] l) (w 761 [3,5] l))) (w 523 [3,7] l))))) (w 383 [3,7] (b 383
                    (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 761 [] l) (w 751 [5] l))) (w 563 [] (b 563 l (w 751 [5]
                    l))))) (w 523 [3,7] (b 523 (w 563 [] l) (w 563 [] l))))) (w 421 [] (b 421 (w 431 [] (b 431 (w 523 [3,7] l) (w
                    523 [3,7] (b 523 (w 563 [] l) (w 563 [] l))))) (w 431 [] (b 431 l (w 523 [3,7] l))))))))) (w 281 [3,5,11] (b 281
                    (w 317 [7] (b 317 (w 383 [] (b 383 (w 523 [3,7] l) (w 523 [3,7] l))) (w 383 [] (b 383 (w 523 [3,7] l) (w 523
                    [3,7] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 523 [3,7] l) (w 523 [3,7] l))) (w 383 [3] (b 383 (w 523
                    [3,7] l) (w 431 [3] (b 431 l (w 523 [3,7] l)))))))))))))))
                  exact run t [131,127,53,47,11] [191,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h131 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h191 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 131) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
              ·
                by_cases h191 : 191 ∈ P
                ·
                  by_cases h197 : 197 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [] (w 81 [3] (w 161 [3,5] (w 211 [11] (b 211 (w 281 [3,11] (b 281 (w 421 [3] (b 421 (w 787 [3,7]
                      l) (w 787 [3,7] l))) (w 383 [3] (b 383 (w 421 [3] (b 421 (w 751 [3,7] l) (w 751 [3,7] l))) (w 421 [3] (b 421 (w
                      563 [3,7] l) (w 563 [3,7] l))))))) (w 281 [3,11] (b 281 (w 561 [3,7] l) (w 317 [] (b 317 (w 633 [3,7] l) (w 383
                      [3] (b 383 (w 751 [3,7] l) (w 563 [3,7] l)))))))))))))
                    exact run t [197,191,127,53,47,11] [131,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h197 (keepPresent h191 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))))) (by decide) (keepAbsent h131 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 197) (more (y := 191) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 211 [5,11] (b 211 (w 263 [3,5,11] (b 263 (w 281 [] (b 281
                      (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))) (w 421 [] (b 421 (w 761 [3,7] l) (w 761
                      [3,7] l))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 1051 [3,5,7,29] l) (w 751 [] l))) (w
                      563 [3,7] l))) (w 421 [] (b 421 (w 563 [3,7] l) (w 563 [3,7] l))))))) (w 281 [] (b 281 (w 383 [3,7] (b 383 (w
                      421 [] (b 421 (w 761 [3,7,17,19] l) (w 761 [3,7,17,19] l))) (w 421 [5] (b 421 (w 761 [3,5,7,17,19] l) (w 761
                      [3,5,7,17,19] l))))) (w 383 [3,7] (b 383 (w 421 [5] (b 421 (w 563 [3,7,17] (b 563 l (w 751 [5,19] l))) (w 563
                      [3,7,17] l))) (w 421 [5] (b 421 (w 431 [] (b 431 (w 751 [3,7,19] l) (w 563 [3,7,17] l))) (w 431 [] (b 431 (w 751
                      [3,7,19] l) (w 563 [3,7,17] l))))))))))) (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 317 [] (b 317 (w 633 [3,7]
                      l) (w 383 [3] (b 383 (w 765 [3,7] l) (w 761 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 751 [3,7] l)
                      (w 563 [3,7] l))) (w 383 [3] (b 383 (w 563 [3,7] l) (w 563 [3,7] l))))))) (w 281 [] (b 281 (w 317 [7] (b 317 (w
                      383 [3] (b 383 (w 765 [3,7,19] l) (w 761 [3,7,17,19] l))) (w 383 [3] (b 383 (w 761 [3,5,7,17,19] l) (w 761
                      [3,5,7,17,19] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 563 [3,7,17] l) (w 563 [3,5,7,17] l))) (w 383 [3] (b
                      383 (w 563 [3,5,7,17] l) (w 431 [3,5] (b 431 l (w 563 [3,7,17] l)))))))))))))))))
                    exact run t [191,127,53,47,11] [197,131,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h191 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h197 (keepAbsent h131 (keepAbsent h107 (keepAbsent h71 hY)))) (more (y := 191) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
                ·
                  by_cases h197 : 197 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 211 [11] (b 211 (w 281 [3,11] (b 281 (w 383 [] (b 383 (w 421
                      [3] (b 421 (w 787 [3,7] l) (w 787 [3,7] l))) (w 421 [3] l))) (w 383 [3,7] (b 383 (w 421 [3] (b 421 (w 563 [3,7]
                      l) (w 563 [3,7] l))) (w 421 [3] l))))) (w 281 [3,11] (b 281 (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [] l))) (w
                      317 [7] (b 317 (w 383 [3] l) (w 383 [3] l)))))))))))
                    exact run t [197,127,53,47,11] [191,131,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                      (keepPresent h197 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h191 (keepAbsent h131 (keepAbsent h107 (keepAbsent h71 hY)))) (more (y := 197) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
                  ·
                    by_cases h211 : 211 ∈ P
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 263 [3,5,7,11] (b 263 (w 281 [] (b 281 (w 383 [7] (b 383 (w
                        421 [] (b 421 (w 761 [3,7] l) (w 761 [3,7] l))) (w 421 [] (b 421 (w 761 [3,5,7] l) (w 761 [3,5,7] l))))) (w 383
                        [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,7] l) (w 563 [3,7] l))) (w 421 [] (b 421 (w 431 [] (b 431 l (w 563 [3,7]
                        l))) (w 431 [] (b 431 l (w 563 [3,7] l))))))))) (w 281 [] (b 281 (w 383 [3,7] (b 383 (w 421 [5] (b 421 (w 761
                        [3,5,7,17,19] l) (w 761 [3,5,7,17,19] l))) (w 421 [5] (b 421 (w 431 [] (b 431 l (w 593 [3,5,7,17] l))) (w 431 []
                        (b 431 l (w 593 [3,5,7,17] l))))))) (w 383 [3,7,17] (b 383 (w 421 [5] (b 421 (w 431 [] (b 431 (w 751 [3,7,19] l)
                        (w 563 [3,7,17] l))) (w 431 [] (b 431 l (w 563 [3,7,17] l))))) (w 421 [5] (b 421 (w 431 [] (b 431 l (w 563
                        [3,7,17] l))) (w 431 [] (b 431 l (w 563 [3,7,17] l)))))))))))))))
                      exact run t [211,127,53,47,11] [197,191,131,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h211 (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 (keepAbsent h107 (keepAbsent h71 hY))))) (more (y := 211) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN)))))
                    ·
                      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                        (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 263 [3,5,7,11] (b 263 (w 281 [] (b 281 (w 317 [7] (b 317 (w
                        383 [] l) (w 383 [] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3] l) (w 383 [3] (b
                        383 (w 563 [3,7] l) (w 431 [3] l))))))) (w 281 [] (b 281 (w 317 [7] (b 317 (w 383 [3] l) (w 383 [3] (b 383 (w
                        761 [3,5,7,17,19] l) (w 431 [3,5] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 563 [3,5,7,17] l) (w 431 [5]
                        l))) (w 383 [3,17] (b 383 (w 431 [3,5] (b 431 l (w 563 [3,7,17] l))) (w 431 [3,5] l)))))))))))))
                      exact run t [127,53,47,11] [211,197,191,131,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                        (keepPresent h127 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h211 (keepAbsent h197 (keepAbsent h191 (keepAbsent h131 (keepAbsent h107 (keepAbsent h71 hY)))))) (more (y := 127) (more (y := 53) (more (y := 47) (more (y := 11) hN))))
            ·
              by_cases h131 : 131 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 191 [11] (b 191 (w 211 [] (b 211 (w 281 [3] (b 281 (w 383 [3]
                  (b 383 (w 421 [] (b 421 (w 523 [7] l) (w 523 [7] l))) (w 421 [] l))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 523
                  [7] l) (w 523 [7] l))) (w 421 [] l))))) (w 281 [3] (b 281 (w 317 [] (b 317 (w 523 [3,7] l) (w 383 [3] l))) (w
                  317 [7] (b 317 (w 383 [3] l) (w 383 [3] l))))))) (w 211 [] (b 211 (w 281 [3,5] (b 281 (w 383 [7] l) (w 383 [3,7]
                  l))) (w 281 [3,5] (b 281 (w 317 [7] l) (w 317 [7] (b 317 l (w 383 [3] l)))))))))))))
                exact run t [131,53,47,11] [127,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h131 (keepPresent h53 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 131) (more (y := 53) (more (y := 47) (more (y := 11) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 211 [] (b 211 (w
                  281 [3] (b 281 (w 421 [3] l) (w 383 [3] l))) (w 281 [3] (b 281 l (w 317 [] l))))) (w 211 [] (b 211 (w 263 [3,5]
                  (b 263 (w 281 [] (b 281 (w 383 [3] l) (w 383 [3,7] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383 [3,7] (b 383 (w
                  421 [5] l) (w 421 [5] l))))))) (w 263 [3,5] (b 263 (w 281 [] (b 281 (w 317 [] (b 317 l (w 383 [3] l))) (w 317
                  [7] (b 317 l (w 383 [3] l))))) (w 281 [] (b 281 (w 317 [7] (b 317 l (w 383 [3] l))) (w 317 [7] (b 317 (w 383 [3]
                  l) (w 383 [3] l))))))))))) (w 197 [] (b 197 (w 211 [] (b 211 (w 281 [3] (b 281 l (w 383 [3,7] l))) (w 281 [3]
                  l))) (w 211 [] (b 211 (w 263 [3,5] (b 263 (w 281 [] (b 281 (w 383 [7] l) (w 383 [3,7] l))) (w 281 [] (b 281 (w
                  383 [3,7] l) (w 383 [3,7,17] l))))) (w 263 [3,5] (b 263 (w 281 [] (b 281 (w 317 [7] l) (w 317 [7] l))) (w 281 []
                  (b 281 (w 317 [7] l) (w 317 [7] (b 317 l (w 383 [3,17] l)))))))))))))))))
                exact run t [53,47,11] [131,127,107,71,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h53 (keepPresent h47 (keepPresent h11 hX))) (by decide) (keepAbsent h131 (keepAbsent h127 (keepAbsent h107 (keepAbsent h71 hY)))) (more (y := 53) (more (y := 47) (more (y := 11) hN)))
      ·
        by_cases h71 : 71 ∈ P
        ·
          by_cases h107 : 107 ∈ P
          ·
            by_cases h127 : 127 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 131 [3,5] (b 131 (w 191 [3,11] (b 191 (w 283 [3,11] (b 283 (w 523 [3,7] (b
                523 (w 751 [5] l) (w 751 [5] l))) (w 523 [3,7] l))) (w 281 [3,11] (b 281 (w 283 [] (b 283 (w 523 [3,7] l) (w 523
                [3,7] l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 523 [3,7] (b 523 (w 751 [5] l) (w 751 [5] l))) (w 523 [3,7]
                l))) (w 383 [3] (b 383 (w 523 [3,7] l) (w 523 [3,5,7] l))))))))) (w 191 [3,5,11] (b 191 (w 263 [3,11] (b 263 (w
                283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))) (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7]
                l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 751 [3,5,7,19] l) (w 563 [3,7,17] l))) (w 383 [3] (b 383 (w 751
                [3,7,19] l) (w 563 [3,5,7,17] l))))))))) (w 197 [] (b 197 (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565 [3,7] l)))
                (w 263 [3,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 383
                [3] (b 383 (w 751 [3,5,7] l) (w 563 [3,7] l))) (w 383 [3] (b 383 (w 751 [3,7] l) (w 563 [3,5,7] l))))))) (w 281
                [] (b 281 (w 283 [] (b 283 (w 383 [3] (b 383 (w 765 [3,5,7,19] l) (w 641 [3,5,7,17] l))) (w 383 [3] (b 383 (w
                765 [3,7,19] l) (w 641 [3,5,7,17] l))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [3,7,17] l) (w 563
                [3,5,7,17] l))) (w 383 [3,7] (b 383 (w 563 [3,5,7,17] l) (w 563 [3,5,7,17] l))))))))))))))))))
              exact run t [127,107,71,47,11] [53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                (keepPresent h127 (keepPresent h107 (keepPresent h71 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h53 hY) (more (y := 127) (more (y := 107) (more (y := 71) (more (y := 47) (more (y := 11) hN)))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 131 [3,5] (b 131 (w 191 [3,11] (b 191 (w 283 [3] (b 283 (w 523 [3,7] l) (w
                523 [3,7] l))) (w 281 [3] (b 281 (w 283 [] (b 283 (w 523 [7] l) (w 523 [7] l))) (w 283 [] (b 283 (w 383 [3] l)
                (w 383 [3] l))))))) (w 191 [3,5,11] (b 191 (w 263 [3] (b 263 (w 283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7] l)))
                (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))) (w 283 [] (b 283 (w 383 [3] l) (w 383 [3]
                l))))))) (w 197 [] (b 197 (w 283 [3] l) (w 263 [3] (b 263 (w 281 [] (b 281 l (w 283 [] (b 283 (w 383 [3] l) (w
                383 [3] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] l)
                (w 383 [3,7] l))))))))))))))))
              exact run t [107,71,47,11] [127,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                (keepPresent h107 (keepPresent h71 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h127 (keepAbsent h53 hY)) (more (y := 107) (more (y := 71) (more (y := 47) (more (y := 11) hN))))
          ·
            by_cases h127 : 127 ∈ P
            ·
              by_cases h131 : 131 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 191 [7,11] (b 191 (w 281 [3,5,11] (b 281 (w 283 [] (b 283 (w
                  383 [3,7] (b 383 (w 523 [3,7] (b 523 (w 761 [3,5] l) (w 761 [3,5] l))) (w 523 [3,7] (b 523 (w 761 [3,5] l) (w
                  761 [3,5] l))))) (w 383 [3,7] (b 383 (w 523 [3,5,7] l) (w 523 [3,5,7] l))))) (w 283 [] (b 283 (w 383 [3,7] (b
                  383 (w 523 [3,7] (b 523 (w 563 [] (b 563 (w 761 [5] l) (w 751 [5] l))) (w 563 [] (b 563 l (w 751 [5] l))))) (w
                  431 [] (b 431 (w 523 [3,7] l) (w 523 [3,7] (b 523 (w 563 [] (b 563 l (w 751 [5] l))) (w 563 [] l))))))) (w 383
                  [3,7] (b 383 (w 523 [3,5,7] (b 523 (w 563 [] l) (w 563 [] l))) (w 431 [5] (b 431 l (w 523 [3,7] l))))))))) (w
                  281 [3,5,11] (b 281 (w 283 [] (b 283 (w 383 [7] (b 383 (w 523 [3,7] l) (w 431 [] (b 431 l (w 523 [3,7] l))))) (w
                  383 [7] (b 383 (w 523 [3,5,7] l) (w 431 [5] l))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 l (w
                  523 [3,7] l))) (w 431 [] (b 431 l (w 523 [3,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 l (w 523 [3,7]
                  l))) (w 431 [5] (b 431 l (w 523 [3,7] l)))))))))))))))
                exact run t [131,127,71,47,11] [107,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h107 (keepAbsent h53 hY)) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 47) (more (y := 11) hN)))))
              ·
                by_cases h191 : 191 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 197 [5,7,11] (b 197 (w 281 [3,11] (b 281 (w 283 [] (b 283
                    (w 383 [3] (b 383 (w 765 [3,5,7] l) (w 761 [3,5,7] l))) (w 383 [3] (b 383 (w 765 [3,7] l) (w 761 [3,5,7] l)))))
                    (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [3,7] l) (w 563 [3,7] l))) (w 383 [3,7] (b 383 (w 563 [3,5,7] l) (w
                    563 [3,5,7] l))))))) (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 761 [3,5,7]
                    l) (w 761 [3,5,7] l))) (w 383 [3,7] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))))) (w 283 [] (b 283 (w 383 [3,7]
                    (b 383 (w 563 [3,7] l) (w 431 [] (b 431 l (w 563 [3,7] l))))) (w 383 [3,7] (b 383 (w 563 [3,5,7] l) (w 431 [5]
                    (b 431 l (w 563 [3,7] l))))))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 761 [3,5,7,17,19] l)
                    (w 431 [5] (b 431 l (w 593 [3,5,7,17] l))))) (w 383 [3,7] (b 383 (w 761 [3,5,7,17,19] l) (w 431 [5] (b 431 l (w
                    593 [3,5,7,17] l))))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 (w 751 [3,5,7,19] l) (w 563
                    [3,7,17] l))) (w 431 [5] (b 431 l (w 563 [3,7,17] l))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 l (w 563
                    [3,7,17] l))) (w 431 [5] (b 431 l (w 563 [3,7,17] l)))))))))))))))))
                  exact run t [191,127,71,47,11] [131,107,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h47 (keepPresent h11 hX))))) (by decide) (keepAbsent h131 (keepAbsent h107 (keepAbsent h53 hY))) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 47) (more (y := 11) hN)))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 197 [5,7,11] (b 197 (w 281 [3,5,11] (b 281 (w 283 [] (b 283
                    (w 383 [7] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))) (w 383 [7] l))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w
                    563 [3,7] l) (w 431 [3] l))) (w 383 [3,7] l))))) (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 383
                    [7] (b 383 (w 761 [3,5,7] l) (w 431 [] l))) (w 383 [7] (b 383 (w 761 [3,5,7] l) (w 431 [5] l))))) (w 283 [] (b
                    283 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 l (w 563 [3,7] l))) (w 431 [] (b 431 l (w 563 [3,7] l))))) (w 383
                    [3,7,17] (b 383 (w 431 [5] l) (w 431 [5] l))))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w
                    431 [5] (b 431 l (w 593 [3,5,7,17] l))) (w 431 [5] l))) (w 383 [3,7,17] (b 383 (w 431 [5] l) (w 431 [5] l)))))
                    (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 l (w 563 [3,7,17] l))) (w 431 [5] (b 431 l (w 563
                    [3,5,7,17] l))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 l (w 563 [3,7,17] l))) (w 431 [5] l)))))))))))))))
                  exact run t [127,71,47,11] [191,131,107,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                    (keepPresent h127 (keepPresent h71 (keepPresent h47 (keepPresent h11 hX)))) (by decide) (keepAbsent h191 (keepAbsent h131 (keepAbsent h107 (keepAbsent h53 hY)))) (more (y := 127) (more (y := 71) (more (y := 47) (more (y := 11) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 131 [3,5] (b 131 (w 191 [3,7,11] (b 191 (w 281 [3,5] (b 281 (w 283 [] (b
                283 (w 383 [3,7] (b 383 (w 523 [7] l) (w 523 [7] l))) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w
                523 [7] l) (w 431 [] l))) (w 383 [3,7] l))))) (w 281 [3,5] (b 281 (w 283 [] (b 283 (w 383 [7] l) (w 383 [7] l)))
                (w 283 [] (b 283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))))) (w 191 [3,5,7,11] (b 191 (w 197 [] (b 197 (w 281
                [3] (b 281 (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l)))))
                (w 263 [3,5] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))) (w 283 [] (b 283 (w 383
                [3,7] l) (w 383 [3,7] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))) (w 283 [] (b
                283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))))))) (w 197 [] (b 197 (w 281 [3,5] (b 281 l (w 283 [] (b 283 (w 383
                [3,7] l) (w 383 [3,7] l))))) (w 263 [3,5] (b 263 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [7] l) (w 383 [7] l)))
                (w 283 [] (b 283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7,17] l)
                (w 383 [3,7,17] l))) (w 283 [] (b 283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))))))))))))))
              exact run t [71,47,11] [127,107,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                (keepPresent h71 (keepPresent h47 (keepPresent h11 hX))) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h53 hY))) (more (y := 71) (more (y := 47) (more (y := 11) hN)))
        ·
          by_cases h107 : 107 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 191 [11] (b 191 (w 281 [3,11] (b 281
              (w 383 [3] l) (w 383 [3,7] (b 383 (w 523 [3,7] l) (w 523 [3,7] l))))) (w 281 [3,5,11] (b 281 (w 383 [7] l) (w
              383 [3,7] l))))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 281 [3,11] (b 281 (w 561 [3,7] l) (w 383 [3] l))) (w
              263 [3,5,11] (b 263 (w 281 [] (b 281 (w 383 [3] l) (w 383 [3,7] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383
              [3,7] l))))))) (w 197 [] (b 197 (w 281 [3,11] (b 281 (w 383 [] l) (w 383 [3,7] l))) (w 263 [3,5,11] (b 263 (w
              281 [] (b 281 (w 383 [7] l) (w 383 [3,7] l))) (w 281 [] (b 281 (w 383 [3,7] l) (w 383 [3,7,17] l))))))))))) (w
              131 [] (b 131 (w 191 [11] (b 191 (w 281 [3] (b 281 (w 383 [3] l) (w 383 [3,7] l))) (w 281 [3,5] l))) (w 191
              [5,7,11] (b 191 (w 197 [] (b 197 (w 281 [3] l) (w 263 [3,5] (b 263 (w 281 [] l) (w 281 [] (b 281 l (w 383 [3,7]
              l))))))) (w 197 [] (b 197 (w 281 [3] l) (w 263 [3,5] (b 263 l (w 281 [] l))))))))))))))
            exact run t [107,47,11] [71,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h107 (keepPresent h47 (keepPresent h11 hX))) (by decide) (keepAbsent h71 (keepAbsent h53 hY)) (more (y := 107) (more (y := 47) (more (y := 11) hN)))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 191 [7,11] (b 191 (w 281 [3,5,11] (b
              281 (w 383 [3,7,17] (b 383 (w 431 [] l) (w 431 [] l))) (w 383 [3,7,17] (b 383 (w 431 [] l) (w 431 [] l))))) (w
              281 [3,5,11] (b 281 (w 383 [7,17] l) (w 383 [3,7,17] l))))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 281
              [3,5,11] (b 281 (w 383 [3,7] l) (w 383 [3,7,17] l))) (w 263 [3,5,11] (b 263 (w 281 [] (b 281 (w 383 [3,7,17] l)
              (w 383 [3,7,17] l))) (w 281 [] (b 281 (w 383 [3,7,17] l) (w 383 [3,7,17] (b 383 (w 431 [5] l) (w 431 [5]
              l))))))))) (w 197 [] (b 197 (w 281 [3,5,11] (b 281 (w 383 [7,17] l) (w 383 [3,7,17] l))) (w 263 [3,5,11] (b 263
              (w 281 [] (b 281 (w 383 [7,17] l) (w 383 [3,7,17] l))) (w 281 [] (b 281 (w 383 [3,7,17] l) (w 383 [3,7,17]
              l))))))))))) (w 131 [] (b 131 (w 191 [7,11] (b 191 (w 281 [3,5] (b 281 (w 383 [3,7,17] l) (w 383 [3,7,17] l)))
              (w 281 [3,5] (b 281 l (w 383 [3,7,17] l))))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 281 [3,5] l) (w 263
              [3,5] (b 263 (w 281 [] (b 281 (w 383 [3,7,17] l) (w 383 [3,7,17] l))) (w 281 [] (b 281 (w 383 [3,7,17] l) (w 383
              [3,7,17] l))))))) (w 197 [] (b 197 (w 281 [3,5] l) (w 263 [3,5] (b 263 (w 281 [] l) (w 281 [] (b 281 l (w 383
              [3,7,17] l))))))))))))))))
            exact run t [47,11] [107,71,53,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h47 (keepPresent h11 hX)) (by decide) (keepAbsent h107 (keepAbsent h71 (keepAbsent h53 hY))) (more (y := 47) (more (y := 11) hN))
    ·
      by_cases h53 : 53 ∈ P
      ·
        by_cases h71 : 71 ∈ P
        ·
          by_cases h107 : 107 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3] (w 81 [3] (w 127 [3] (b 127 (w 211 [3,5] (b 211 (w 283 [3,11] (b 283 (w 421 [3] l) (w 421
              [3] l))) (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))) (w 211 [3,5] (b 211 (w 283 [3] l) (w 283 [3]
              l))))))))
            exact run t [107,71,53,11] [47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h107 (keepPresent h71 (keepPresent h53 (keepPresent h11 hX)))) (by decide) (keepAbsent h47 hY) (more (y := 107) (more (y := 71) (more (y := 53) (more (y := 11) hN))))
          ·
            by_cases h127 : 127 ∈ P
            ·
              by_cases h131 : 131 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [5] (w 81 [3] (w 161 [3,5,11] (w 191 [] (b 191 (w 211 [] (b 211 (w 283 [3,11] (b 283 (w 383 [3]
                  (b 383 (w 421 [] (b 421 (w 523 [3,7] (b 523 (w 1045 [3,5,7,29] l) (w 1045 [3,5,7,29] l))) (w 523 [3,7] l))) (w
                  421 [] (b 421 (w 523 [3,7] l) (w 523 [3,7] l))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 523 [3,7] l) (w 523
                  [3,7] l))) (w 421 [] l))))) (w 283 [3,11] (b 283 (w 317 [] (b 317 (w 523 [3,7] l) (w 383 [3] (b 383 (w 523 [3,7]
                  l) (w 523 [3,7] l))))) (w 317 [] (b 317 (w 523 [3,7] l) (w 383 [3] l))))))) (w 211 [] (b 211 (w 283 [3,11] (b
                  283 (w 383 [7] (b 383 (w 421 [] (b 421 (w 523 [3,7] l) (w 523 [3,7] l))) (w 421 [] l))) (w 383 [7] l))) (w 283
                  [3,11] (b 283 (w 317 [7] (b 317 (w 383 [] l) (w 383 [] l))) (w 317 [7] (b 317 l (w 383 [] l)))))))))))))
                exact run t [131,127,71,53,11] [107,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h131 (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h11 hX))))) (by decide) (keepAbsent h107 (keepAbsent h47 hY)) (more (y := 131) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 11) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 161 [3,5,11] (w 191 [5] (b 191 (w 197 [] (b 197 (w 211 [] (b 211 (w 283
                  [3,11] (b 283 (w 421 [3] l) (w 421 [3] l))) (w 283 [3,11] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))) (w 211 []
                  (b 211 (w 263 [3,11] (b 263 (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,5,7] l) (w 841 [3,5,7]
                  l))) (w 421 [] l))) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 761 [3,5,7,17,19]
                  l) (w 761 [3,5,7,17,19] l))) (w 421 [5] (b 421 (w 761 [3,5,7,17,19] l) (w 761 [3,5,7,17,19] l))))) (w 383 [3,7]
                  (b 383 (w 421 [] l) (w 421 [5] l))))))) (w 263 [3,11] (b 263 (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l)
                  (w 383 [3] l))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] l))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [3]
                  l) (w 383 [3] l))) (w 317 [7] (b 317 (w 383 [3] l) (w 383 [3] l))))))))))) (w 197 [] (b 197 (w 211 [] (b 211 (w
                  283 [3,11] (b 283 (w 383 [] l) (w 383 [] l))) (w 283 [3,11] l))) (w 211 [] (b 211 (w 263 [3,5,11] (b 263 (w 283
                  [] (b 283 (w 383 [7] l) (w 383 [7] l))) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 263 [3,5,11] (b
                  263 (w 283 [] (b 283 (w 317 [7] (b 317 l (w 383 [] l))) (w 317 [7] l))) (w 283 [] (b 283 (w 317 [7] (b 317 (w
                  383 [3] l) (w 383 [3] l))) (w 317 [7] (b 317 l (w 383 [3] l)))))))))))))))))
                exact run t [127,71,53,11] [131,107,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                  (keepPresent h127 (keepPresent h71 (keepPresent h53 (keepPresent h11 hX)))) (by decide) (keepAbsent h131 (keepAbsent h107 (keepAbsent h47 hY))) (more (y := 127) (more (y := 71) (more (y := 53) (more (y := 11) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 131 [3,5] (b 131 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 283 [3] (b 283 (w
                383 [3] l) (w 383 [3] l))) (w 283 [3] l))) (w 211 [] (b 211 (w 283 [3] l) (w 283 [3] l))))) (w 191 [3,5,11] (b
                191 (w 197 [] (b 197 (w 211 [] (b 211 (w 283 [3] l) (w 283 [3] l))) (w 211 [] (b 211 (w 263 [3] (b 263 (w 283 []
                l) (w 283 [] (b 283 (w 383 [3,7] l) (w 383 [3,7] l))))) (w 263 [3] (b 263 l (w 283 [] l))))))) (w 197 [] (b 197
                (w 211 [] l) (w 211 [] (b 211 (w 263 [3,5] (b 263 l (w 283 [] l))) (w 263 [3,5] l))))))))))))
              exact run t [71,53,11] [127,107,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
                (keepPresent h71 (keepPresent h53 (keepPresent h11 hX))) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h47 hY))) (more (y := 71) (more (y := 53) (more (y := 11) hN)))
        ·
          by_cases h107 : 107 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 191 [] (b 191 (w 211 [] (b 211 (w 421
              [3,11] l) (w 421 [3,11] l))) (w 211 [] (b 211 (w 383 [3,11] l) (w 317 [3,11] l))))) (w 191 [5,11] (b 191 (w 211
              [] (b 211 (w 263 [3,11] (b 263 (w 421 [3] l) (w 383 [3] l))) (w 263 [3,11] (b 263 (w 525 [3,7] l) (w 317 []
              l))))) (w 197 [] (b 197 (w 211 [] (b 211 (w 421 [3,11] l) (w 421 [3,11] l))) (w 211 [] (b 211 (w 263 [3,11] (b
              263 (w 383 [] l) (w 383 [3,7] l))) (w 263 [3,11] (b 263 l (w 317 [7] l))))))))))) (w 131 [] (b 131 (w 191 [] (b
              191 (w 211 [] (b 211 (w 421 [3] l) (w 421 [3] l))) (w 211 [] l))) (w 191 [5,11] (b 191 (w 211 [] (b 211 (w 263
              [3] l) (w 263 [3] l))) (w 197 [] (b 197 l (w 211 [] l))))))))))))
            exact run t [107,53,11] [71,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h107 (keepPresent h53 (keepPresent h11 hX))) (by decide) (keepAbsent h71 (keepAbsent h47 hY)) (more (y := 107) (more (y := 53) (more (y := 11) hN)))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 127 [3,5] (b 127 (w 131 [] (b 131 (w 191 [7,11] (b 191 (w 211 [] (b 211 (w
              383 [3,5,7,11] l) (w 317 [3,5,7,11] l))) (w 211 [] (b 211 (w 383 [3,5,7,11,17] l) (w 317 [3,5,7,11] l))))) (w
              191 [5,7,11] (b 191 (w 197 [] (b 197 (w 211 [] (b 211 (w 383 [3,7,11] l) (w 317 [3,7,11] l))) (w 211 [] (b 211
              (w 263 [3,5,11] (b 263 (w 383 [3,7] l) (w 383 [3,7,17] l))) (w 263 [3,5,11] (b 263 (w 317 [7] l) (w 317 [7]
              l))))))) (w 197 [] (b 197 (w 211 [] (b 211 (w 383 [3,5,7,11] l) (w 317 [3,5,7,11] l))) (w 211 [] (b 211 (w 263
              [3,5,11] (b 263 (w 383 [7,17] l) (w 383 [3,7,17] l))) (w 263 [3,5,11] (b 263 (w 317 [7] l) (w 317 [7]
              l))))))))))) (w 131 [] (b 131 (w 191 [7,11] (b 191 (w 211 [] (b 211 (w 383 [3,5,7] l) (w 317 [3,5,7] l))) (w 211
              [] (b 211 (w 383 [3,5,7,17] l) (w 317 [3,5,7] l))))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 211 [] l) (w 211
              [] (b 211 (w 263 [3,5] (b 263 l (w 383 [3,7,17] l))) (w 263 [3,5] l))))) (w 197 [] (b 197 l (w 211 [] (b 211 (w
              263 [3,5] l) (w 263 [3,5] l))))))))))))))
            exact run t [53,11] [107,71,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
              (keepPresent h53 (keepPresent h11 hX)) (by decide) (keepAbsent h107 (keepAbsent h71 (keepAbsent h47 hY))) (more (y := 53) (more (y := 11) hN))
      ·
        by_cases h71 : 71 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,11] (b 191 (w
            283 [3,11] (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [3,11] l))) (w 191 [3,5,11] (b 191 (w 197 [] (b 197 (w
            283 [3,11] l) (w 263 [3,11] (b 263 (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7]
            l) (w 383 [3,7] l))))))) (w 197 [] (b 197 (w 283 [3,11] l) (w 263 [3,5,11] (b 263 l (w 283 [] l))))))))) (w 131
            [] (b 131 (w 191 [3,11] (b 191 (w 283 [3] l) (w 283 [3] l))) (w 191 [3,5,11] (b 191 (w 197 [] (b 197 l (w 263
            [3] l))) (w 197 [] (b 197 l (w 263 [3,5] l))))))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [3,7,11] (b 191 (w
            283 [3,5,11] (b 283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))) (w 283 [3,5,11] (b 283 (w 383 [7,17] l) (w 383
            [7,17] l))))) (w 191 [3,5,7,11] (b 191 (w 197 [] (b 197 (w 283 [3,5,11] l) (w 263 [3,5,11] (b 263 (w 283 [] (b
            283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))) (w 283 [] (b 283 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))))) (w 197
            [] (b 197 (w 283 [3,5,11] l) (w 263 [3,5,11] (b 263 (w 283 [] l) (w 283 [] (b 283 (w 383 [3,7,17] l) (w 383
            [3,7,17] l))))))))))) (w 131 [] (b 131 (w 191 [3,7,11] (b 191 (w 283 [3,5] l) (w 283 [3,5] l))) (w 191
            [3,5,7,11] (b 191 (w 197 [] (b 197 (w 283 [3,5] l) (w 263 [3,5] l))) (w 197 [] (b 197 (w 283 [3,5] l) (w 263
            [3,5] l))))))))))))))
          exact run t [71,11] [53,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
            (keepPresent h71 (keepPresent h11 hX)) (by decide) (keepAbsent h53 (keepAbsent h47 hY)) (more (y := 71) (more (y := 11) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 21 [3] (w 41 [3,5] (w 81 [3,5] (w 107 [3,5] (b 107 (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [7,11] (b 191 (w
            381 [3,5,7,11] l) (w 381 [3,5,7,11,17] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 383 [3,7,11] l) (w 263
            [3,5,11] (b 263 l (w 383 [3,7,17] l))))) (w 197 [] (b 197 (w 383 [3,5,7,11] l) (w 263 [3,5,11] l))))))) (w 131
            [] (b 131 (w 191 [7,11] (b 191 (w 381 [3,5,7] l) (w 381 [3,5,7,17] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197
            l (w 263 [3,5] l))) (w 197 [] (b 197 l (w 263 [3,5] l))))))))) (w 127 [] (b 127 (w 131 [] (b 131 (w 191 [7,11]
            (b 191 (w 381 [3,5,7,11,17] l) (w 381 [3,5,7,11,17] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 383
            [3,5,7,11,17] l) (w 263 [3,5,11] (b 263 (w 383 [3,7,17] l) (w 383 [3,7,17] l))))) (w 197 [] (b 197 (w 383
            [3,5,7,11,17] l) (w 263 [3,5,11] (b 263 l (w 383 [3,7,17] l))))))))) (w 131 [] (b 131 (w 191 [7,11] (b 191 (w
            381 [3,5,7,17] l) (w 381 [3,5,7,17] l))) (w 191 [5,7,11] (b 191 (w 197 [] (b 197 (w 383 [3,5,7,17] l) (w 263
            [3,5] l))) (w 197 [] (b 197 (w 383 [3,5,7,17] l) (w 263 [3,5] l))))))))))))))
          exact run t [11] [71,53,47,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
            (keepPresent h11 hX) (by decide) (keepAbsent h71 (keepAbsent h53 (keepAbsent h47 hY))) (more (y := 11) hN)
  ·
    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
      (w 21 [3] (w 41 [5] (w 47 [] (b 47 (w 53 [] (b 53 (w 71 [3] (b 71 (w 107 [3,5] (b 107 l (w 127 [] l))) (w 107
      [3,5] (b 107 l (w 127 [] l))))) (w 71 [3] (b 71 (w 107 [3,5] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 191
      [3,7,11] l) (w 191 [3,7,11] l))))) (w 107 [3,5] (b 107 (w 127 [] l) (w 127 [] (b 127 (w 191 [7,11] l) (w 191
      [7,11] l))))))))) (w 53 [] (b 53 (w 71 [3] (b 71 (w 107 [3,5] l) (w 107 [3,5] (b 107 l (w 127 [] l))))) (w 71
      [3] (b 71 (w 107 [5] (b 107 l (w 127 [] l))) (w 107 [5] (b 107 l (w 127 [] l)))))))))))
    exact run t [] [11,5,7,13,17,19,103,617,398581,23,31,43] 11 (by decide +kernel)
      hX (by decide) (keepAbsent h11 hY) hN

-- e13_no47 uses 15 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e13_no47 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*32768*∏ p ∈ P, (p+1) = 2^(m+1)*19683*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(9+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([11,43] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([5,7,13,17,19,103,617,398581,23,31,47] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 13 → p ∈ ([11,43] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 9) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 13 → p ∈ X) : ∀ p ∈ P, p < 13 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h53 : 53 ∈ P
  ·
    by_cases h71 : 71 ∈ P
    ·
      by_cases h107 : 107 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [] (w 97 [3,5] (w 127 [3] (b 127 (w 211 [3] (b 211 (w 283 [3,11] (b 283 (w 421 [7] (b 421 (w 841
          [3,5,7] (w 1681 [3,5,29] l)) (w 841 [3,5,7] (w 1681 [3,5] l)))) (w 421 [7] (b 421 (w 841 [3,7] (w 1681 [3,5,29]
          l)) (w 841 [3,7] l))))) (w 283 [3,11] (b 283 (w 565 [3,7] (w 1129 [3,5,7] l)) (w 565 [3,7] (w 1129 [3,5,7]
          l)))))) (w 211 [3] (b 211 (w 283 [3] (b 283 (w 421 [7] (b 421 (w 841 [3,5,7] l) (w 841 [3,5,7] l))) (w 421 [7]
          (b 421 (w 841 [3,7] l) (w 841 [3,7] l))))) (w 283 [3] (b 283 (w 565 [3,7] l) (w 565 [3,7] l))))))))))
        exact run t [107,71,53,11,43] [5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
          (keepPresent h107 (keepPresent h71 (keepPresent h53 hX))) (by decide) hY (more (y := 107) (more (y := 71) (more (y := 53) hN)))
      ·
        by_cases h127 : 127 ∈ P
        ·
          by_cases h191 : 191 ∈ P
          ·
            by_cases h211 : 211 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,11] (b 257 (w 283 [] (b 283 (w 383 [3] (b 383 (w 421 []
                (b 421 (w 841 [3,5,7] (w 1531 [3,5,13,29] l)) (w 841 [3,5,7] (w 1531 [3,5,13] l)))) (w 421 [] (b 421 (w 761
                [3,5,7] (b 761 (w 1521 [3,7,13,29] l) (w 1521 [3,5,7,13,29] l))) (w 761 [3,5,7] (b 761 (w 1521 [3,7,13] l) (w
                1521 [3,5,7,13] l))))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,7] (w 1531 [3,5,13,29] l)) (w 841 [3,7] (w
                1531 [3,5,13] l)))) (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1521 [3,5,7,13,29] l) (w 1521 [3,5,7,13,23,29]
                l))) (w 761 [3,5,7] (b 761 (w 1521 [3,5,7,13] l) (w 1521 [3,5,7,13,23] l))))))))) (w 283 [] (b 283 (w 383 [3,7]
                (b 383 (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1521 [3,5,7,29] l) (w 1031 [3,5,7,13,29] (b 1031 (w 1531 [3] l)
                (w 1523 [3,5] l))))) (w 761 [3,5,7] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] (b 1031 l (w 1523 [3,5]
                l))))))) (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1031 [3,7,13,29] l) (w 773 [7,13] (b 773 (w 1545 [3,5,29] l)
                (w 1031 [3,5,29] (b 1031 l (w 1151 [3,5] l))))))) (w 761 [3,5,7] (b 761 (w 1031 [3,7,13] l) (w 773 [7,13] (b 773
                l (w 1031 [3,5] l))))))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1521 [3,5,7,29] l) (w
                1031 [3,5,7,13,23,29] l))) (w 761 [3,5,7] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13,23] l))))) (w 421 [] (b
                421 (w 761 [3,5,7] (b 761 (w 1031 [3,7,13,23,29] l) (w 773 [7,13] (b 773 l (w 1031 [3,5,23,29] l))))) (w 761
                [3,5,7] (b 761 l (w 773 [7,13] (b 773 l (w 1031 [3,5,23] l)))))))))))))))))
              exact run t [211,191,127,71,53,11,43] [107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
                (keepPresent h211 (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h53 hX))))) (by decide) (keepAbsent h107 hY) (more (y := 211) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 53) hN)))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,11] (b 257 (w 283 [] (b 283 (w 317 [] (b 317 (w 633
                [3,5,7] (w 1265 [3,5,7,13] l)) (w 383 [3] (b 383 (w 765 [3,5,7] (w 1529 [3,5,7,13] l)) (w 761 [3,5,7] (b 761 l
                (w 1521 [3,5,7,13,31] l))))))) (w 317 [] (b 317 (w 633 [3,7] (w 1265 [3,5,7,13] l)) (w 383 [3] (b 383 (w 765
                [3,7] l) (w 761 [3,5,7] l))))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 765 [3,5,7] (w 1529
                [3,5,7] l)) (w 761 [3,5,7] (b 761 l (w 1031 [3,5,7,13] l))))) (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761 (w 1521
                [3,5,7] l) (w 1031 [3,5,7,13] l))) (w 761 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 765 [3,7] l)
                (w 761 [3,5,7] l))) (w 383 [3,7] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l)))))))))))))
              exact run t [191,127,71,53,11,43] [211,107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
                (keepPresent h191 (keepPresent h127 (keepPresent h71 (keepPresent h53 hX)))) (by decide) (keepAbsent h211 (keepAbsent h107 hY)) (more (y := 191) (more (y := 127) (more (y := 71) (more (y := 53) hN))))
          ·
            by_cases h211 : 211 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383 [7] (b 383 (w 421
                [] (b 421 (w 761 [3,5,7] (b 761 (w 1521 [3,13,29] l) (w 1521 [3,5,13,29] l))) (w 761 [3,5,7] (b 761 (w 1521
                [3,13] l) (w 1521 [3,5,13] l))))) (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1521 [3,13,29] l) (w 1151
                [3,5,13,29] l))) (w 761 [3,5,7] (b 761 l (w 1151 [3,5,13] l))))))) (w 383 [7] (b 383 (w 421 [] (b 421 (w 761
                [3,5,7] (b 761 (w 1521 [3,5,13,29] l) (w 1521 [3,5,13,23,29] l))) (w 761 [3,5,7] l))) (w 421 [] (b 421 (w 761
                [3,5,7] l) (w 761 [3,5,7] l))))))) (w 283 [] (b 283 (w 383 [7] (b 383 (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w
                1031 [3,13,29] l) (w 773 [3,13] (b 773 l (w 1031 [3,5,29] l))))) (w 761 [3,5,7] (b 761 (w 1031 [3,13] l) (w 773
                [3,13] (b 773 l (w 1031 [3,5] l))))))) (w 421 [] (b 421 (w 431 [] (b 431 (w 861 [3,5,7,29] l) (w 761 [3,5,7] (b
                761 (w 773 [13] l) (w 773 [13] (b 773 l (w 863 [29] l))))))) (w 431 [] (b 431 (w 861 [3,5,7] l) (w 761 [3,5,7]
                l))))))) (w 383 [7] (b 383 (w 421 [] (b 421 (w 761 [3,5,7] (b 761 l (w 773 [3,13] (b 773 l (w 1031 [3,5,23,29]
                l))))) (w 761 [3,5,7] l))) (w 421 [] (b 421 (w 431 [5] (b 431 (w 861 [3,7,29] l) (w 761 [3,5,7] l))) (w 431 [5]
                (b 431 (w 861 [3,7] l) (w 761 [3,5,7] l)))))))))))))))
              exact run t [211,127,71,53,11,43] [191,107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
                (keepPresent h211 (keepPresent h127 (keepPresent h71 (keepPresent h53 hX)))) (by decide) (keepAbsent h191 (keepAbsent h107 hY)) (more (y := 211) (more (y := 127) (more (y := 71) (more (y := 53) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 317 [7] (b 317 (w 383
                [] (b 383 (w 765 [3,5,7] l) (w 761 [3,5,7] l))) (w 383 [] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))))) (w 317
                [7] (b 317 (w 383 [] (b 383 (w 765 [3,7] l) (w 761 [3,5,7] l))) (w 383 [] (b 383 (w 761 [3,5,7] l) (w 761
                [3,5,7] l))))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [7] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))) (w
                383 [7] (b 383 (w 761 [3,5,7] l) (w 431 [3] (b 431 (w 861 [3,5,7] l) (w 761 [3,5,7] l))))))) (w 317 [7] (b 317
                (w 383 [7] (b 383 (w 761 [3,5,7] l) (w 761 [3,5,7] l))) (w 383 [7] (b 383 (w 761 [3,5,7] l) (w 431 [3,5] (b 431
                (w 861 [3,7] l) (w 761 [3,5,7] l)))))))))))))))
              exact run t [127,71,53,11,43] [211,191,107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
                (keepPresent h127 (keepPresent h71 (keepPresent h53 hX))) (by decide) (keepAbsent h211 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 127) (more (y := 71) (more (y := 53) hN)))
        ·
          by_cases h191 : 191 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 211 [] (b 211 (w 257 [3] (b 257 (w 283 [] (b 283 (w 383 [3] (b
              383 (w 421 [] (b 421 (w 841 [3,5,7] l) (w 841 [3,5,7] l))) (w 421 [] (b 421 (w 841 [3,5,7,13] l) (w 841
              [3,5,7,13] l))))) (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))) (w 421 [] (b 421 (w 841
              [3,5,7,13] l) (w 841 [3,5,7,13] l))))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 841 [3,5,7,13]
              l) (w 841 [3,5,7,13] l))) (w 421 [] (b 421 (w 773 [3,5,7,13] l) (w 773 [3,5,7,13] l))))) (w 383 [3,7] (b 383 (w
              421 [] (b 421 (w 841 [3,5,7,13] l) (w 841 [3,5,7,13] l))) (w 421 [] (b 421 (w 773 [3,5,7,13] l) (w 773
              [3,5,7,13] l))))))))) (w 257 [3] (b 257 (w 283 [] (b 283 (w 317 [] (b 317 (w 633 [3,5,7] l) (w 383 [3] (b 383 (w
              765 [3,5,7] l) (w 765 [3,5,7] l))))) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3] (b 383 (w 765 [3,7] l) (w 765
              [3,5,7] l))))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))) (w
              383 [3,7] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 765 [3,7] l)
              (w 765 [3,5,7] l))) (w 383 [3,7] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l)))))))))))))))
            exact run t [191,71,53,11,43] [127,107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
              (keepPresent h191 (keepPresent h71 (keepPresent h53 hX))) (by decide) (keepAbsent h127 (keepAbsent h107 hY)) (more (y := 191) (more (y := 71) (more (y := 53) hN)))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 211 [] (b 211 (w 257 [3,5] (b 257 (w 283 [] (b 283 (w 383 [7]
              (b 383 (w 421 [] (b 421 (w 841 [3,5,7,13] l) (w 841 [3,5,7,13] l))) (w 421 [] (b 421 (w 841 [3,5,7,13] l) (w 841
              [3,5,7,13] l))))) (w 383 [7] (b 383 (w 421 [] (b 421 (w 841 [3,5,7,13] l) (w 841 [3,5,7,13] l))) (w 421 [] (b
              421 (w 841 [3,5,7,13] l) (w 841 [3,5,7,13] l))))))) (w 283 [] (b 283 (w 383 [7] (b 383 (w 421 [] (b 421 (w 773
              [3,5,7,13] l) (w 773 [3,5,7,13] l))) (w 421 [] (b 421 (w 431 [] (b 431 (w 861 [3,5,7,29] l) (w 773 [3,5,7,13]
              l))) (w 431 [] (b 431 l (w 773 [3,5,7,13] l))))))) (w 383 [7] (b 383 (w 421 [] (b 421 (w 773 [3,5,7,13] l) (w
              773 [3,5,7,13] l))) (w 421 [] (b 421 (w 431 [5] (b 431 l (w 773 [3,5,7,13] l))) (w 431 [5] (b 431 l (w 773
              [3,5,7,13] l))))))))))) (w 257 [3,5] (b 257 (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [] (b 383 (w 765 [3,5,7]
              l) (w 765 [3,5,7] l))) (w 383 [] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [] l)
              (w 383 [] l))))) (w 283 [] (b 283 (w 317 [7] (b 317 (w 383 [7] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))) (w
              383 [7] (b 383 (w 765 [3,5,7] l) (w 431 [3] l))))) (w 317 [7] (b 317 (w 383 [7] l) (w 383 [7] (b 383 (w 765
              [3,5,7] l) (w 431 [3,5] l)))))))))))))))
            exact run t [71,53,11,43] [191,127,107,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
              (keepPresent h71 (keepPresent h53 hX)) (by decide) (keepAbsent h191 (keepAbsent h127 (keepAbsent h107 hY))) (more (y := 71) (more (y := 53) hN))
    ·
      by_cases h107 : 107 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [5] (w 97 [3,5] (w 127 [3] (b 127 (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 257 [3,11] (b 257 (w
          421 [3] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 841 [3,7] l) (w 841
          [3,7] l))) (w 421 [] (b 421 (w 641 [3,5,7] l) (w 641 [3,5,7] l))))))) (w 257 [3,11] (b 257 (w 513 [3,7] l) (w
          317 [] (b 317 (w 633 [3,7] l) (w 383 [3,7] (b 383 (w 765 [3,7] l) (w 641 [3,5,7] l))))))))) (w 211 [] (b 211 (w
          257 [3,11] (b 257 (w 383 [] (b 383 (w 421 [] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))) (w 421 [] (b 421 (w 641
          [3,7] l) (w 641 [3,7] l))))) (w 383 [7] (b 383 (w 421 [] (b 421 (w 641 [3,5,7] l) (w 641 [3,5,7] l))) (w 421 []
          (b 421 (w 641 [3,5,7] l) (w 641 [3,5,7] l))))))) (w 257 [3,11] (b 257 (w 317 [] (b 317 (w 633 [3,7] l) (w 383 []
          (b 383 (w 765 [3,7] l) (w 641 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [7] (b 383 (w 765 [3,7] l) (w 641 [3,5,7]
          l))) (w 383 [7] (b 383 (w 641 [3,5,7] l) (w 641 [3,5,7] l))))))))))) (w 191 [3,11] (b 191 (w 211 [] (b 211 (w
          257 [3] (b 257 (w 421 [3] l) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 841 [3,7] l) (w 841 [3,7] l))) (w 421 []
          l))))) (w 257 [3] (b 257 (w 513 [3,7] l) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3,7] l))))))) (w 211 [] (b 211
          (w 257 [3] (b 257 (w 383 [] l) (w 383 [7] l))) (w 257 [3] (b 257 (w 317 [] l) (w 317 [7] l))))))))))))
        exact run t [107,53,11,43] [71,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
          (keepPresent h107 (keepPresent h53 hX)) (by decide) (keepAbsent h71 hY) (more (y := 107) (more (y := 53) hN))
      ·
        by_cases h127 : 127 ∈ P
        ·
          by_cases h191 : 191 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 211 [] (b 211 (w 257 [3,5,11] (b 257 (w 383 [3,7] (b 383 (w
              421 [] (b 421 (w 761 [3,5,7] l) (w 761 [3,5,7] l))) (w 421 [] (b 421 (w 431 [] (b 431 (w 861 [3,7,29] l) (w 761
              [3,5,7] l))) (w 431 [] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] l))))))) (w 383 [3,7,17] (b 383 (w 421 [] (b 421 (w
              431 [] (b 431 (w 861 [3,7,29] l) (w 761 [3,5,7] l))) (w 431 [] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] l))))) (w
              421 [] (b 421 (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647
              [3,5,7] l))))))))) (w 257 [3,5,11] (b 257 (w 317 [7] (b 317 (w 383 [3] (b 383 (w 761 [3,7] l) (w 761 [3,5,7]
              l))) (w 383 [3] (b 383 (w 761 [3,5,7] l) (w 431 [3] (b 431 l (w 761 [3,5,7] l))))))) (w 317 [7] (b 317 (w 383
              [3,7] (b 383 (w 761 [3,5,7] l) (w 431 [] (b 431 l (w 761 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [3] (b 431
              (w 861 [3,7] l) (w 761 [3,5,7] l))) (w 431 [3] (b 431 l (w 647 [3,5,7] l)))))))))))))))
            exact run t [191,127,53,11,43] [107,71,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
              (keepPresent h191 (keepPresent h127 (keepPresent h53 hX))) (by decide) (keepAbsent h107 (keepAbsent h71 hY)) (more (y := 191) (more (y := 127) (more (y := 53) hN)))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 211 [] (b 211 (w 257 [3,5,11] (b 257 (w 383 [7,17] (b 383 (w
              421 [] (b 421 (w 431 [] (b 431 (w 861 [3,7,29] l) (w 761 [3,5,7] l))) (w 431 [] (b 431 l (w 761 [3,5,7] l)))))
              (w 421 [] (b 421 (w 431 [] (b 431 l (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))))) (w 383 [7,17]
              (b 383 (w 421 [] (b 421 (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7]
              l))))) (w 421 [] (b 421 (w 431 [] (b 431 l (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))))))) (w
              257 [3,5,11] (b 257 (w 317 [7] (b 317 (w 383 [] (b 383 (w 761 [3,5,7] l) (w 431 [] l))) (w 383 [17] (b 383 (w
              431 [3] (b 431 l (w 761 [3,5,7] l))) (w 431 [3] l))))) (w 317 [7] (b 317 (w 383 [7,17] (b 383 (w 431 [] (b 431 l
              (w 761 [3,5,7] l))) (w 431 [] l))) (w 383 [7,17] (b 383 (w 431 [3] (b 431 l (w 647 [3,5,7] l))) (w 431 [3]
              l)))))))))))))
            exact run t [127,53,11,43] [191,107,71,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
              (keepPresent h127 (keepPresent h53 hX)) (by decide) (keepAbsent h191 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 127) (more (y := 53) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,7,11] (b 191 (w 211 [] (b 211 (w 257 [3,5] (b 257 (w 383 [3,7] (b 383
            (w 421 [] l) (w 421 [] l))) (w 383 [3,7,17] (b 383 (w 421 [] (b 421 (w 431 [] (b 431 l (w 773 [3,5,7,13] l))) (w
            431 [] l))) (w 421 [] l))))) (w 257 [3,5] (b 257 (w 317 [7] (b 317 (w 383 [3] l) (w 383 [3] l))) (w 317 [7] (b
            317 (w 383 [3,7] l) (w 383 [3,7,17] l))))))) (w 211 [] (b 211 (w 257 [3,5] (b 257 (w 383 [7,17] l) (w 383 [7,17]
            l))) (w 257 [3,5] (b 257 (w 317 [7] l) (w 317 [7] (b 317 l (w 383 [7,17] l))))))))))))
          exact run t [53,11,43] [127,107,71,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
            (keepPresent h53 hX) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 53) hN)
  ·
    by_cases h71 : 71 ∈ P
    ·
      by_cases h107 : 107 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [5] (w 97 [3,5] (w 127 [] (b 127 (w 191 [3,11] (b 191 (w 257 [3,11] (b 257 (w 283 [] (b 283 (w
          383 [3] (b 383 (w 765 [3,5,7] l) (w 641 [3,5,7] l))) (w 383 [3] (b 383 (w 765 [3,7] l) (w 641 [3,5,7] l))))) (w
          283 [] (b 283 (w 383 [3,7] (b 383 (w 641 [3,5,7] l) (w 641 [3,5,7] l))) (w 383 [3,7] (b 383 (w 641 [3,5,7] l) (w
          641 [3,5,7] l))))))) (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383 [7] (b 383 (w 641 [3,5,7] l) (w 641 [3,5,7]
          l))) (w 383 [7] (b 383 (w 641 [3,5,7] l) (w 641 [3,5,7] l))))) (w 283 [] (b 283 (w 383 [7] (b 383 (w 641 [3,5,7]
          l) (w 431 [7] (b 431 l (w 641 [3,5,7] l))))) (w 383 [7] (b 383 (w 641 [3,5,7] l) (w 431 [5,7] l))))))))) (w 191
          [3,11] (b 191 (w 257 [3] (b 257 (w 283 [] (b 283 (w 383 [3] l) (w 383 [3] l))) (w 283 [] (b 283 (w 383 [3,7] (b
          383 (w 641 [5,7] l) (w 641 [5,7] l))) (w 383 [3,7] l))))) (w 257 [3,5] (b 257 (w 283 [] (b 283 (w 383 [7] l) (w
          383 [7] l))) (w 283 [] (b 283 (w 383 [7] l) (w 383 [7] l))))))))))))
        exact run t [107,71,11,43] [53,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
          (keepPresent h107 (keepPresent h71 hX)) (by decide) (keepAbsent h53 hY) (more (y := 107) (more (y := 71) hN))
      ·
        by_cases h127 : 127 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,7,11] (b 191 (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383 [3,7,17]
            (b 383 (w 431 [] (b 431 (w 861 [3,5,7] l) (w 761 [3,5,7] l))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7]
            l))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 l (w 761 [3,5,7] l))) (w 431 [5] (b 431 l (w 647 [3,5,7]
            l))))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))) (w 431
            [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 (w 761 [3,5,7] l) (w
            647 [3,5,7] l))) (w 431 [5] (b 431 l (w 647 [3,5,7] l))))))))) (w 257 [3,5,11] (b 257 (w 283 [] (b 283 (w 383
            [7,17] (b 383 (w 431 [] (b 431 l (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))) (w 383 [7,17] (b
            383 (w 431 [5] (b 431 l (w 647 [3,5,7] l))) (w 431 [5] l))))) (w 283 [] (b 283 (w 383 [7,17] (b 383 (w 431 [] (b
            431 l (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))) (w 383 [7,17] (b 383 (w 431 [5] (b 431 l (w
            647 [3,5,7] l))) (w 431 [5] l))))))))))))
          exact run t [127,71,11,43] [107,53,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
            (keepPresent h127 (keepPresent h71 hX)) (by decide) (keepAbsent h107 (keepAbsent h53 hY)) (more (y := 127) (more (y := 71) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,7,11] (b 191 (w 257 [3,5] (b 257 (w 283 [] (b 283 (w 383 [3,7,17] (b
            383 (w 431 [] l) (w 431 [] l))) (w 383 [3,7,17] l))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [] l) (w 431
            [] l))) (w 383 [3,7,17] l))))) (w 257 [3,5] (b 257 (w 283 [] (b 283 (w 383 [7,17] l) (w 383 [7,17] l))) (w 283
            [] (b 283 (w 383 [7,17] l) (w 383 [7,17] l))))))))))
          exact run t [71,11,43] [127,107,53,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
            (keepPresent h71 hX) (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h53 hY))) (more (y := 71) hN)
    ·
      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
        (w 25 [3] (w 49 [5] (w 97 [3,5] (w 107 [] (b 107 (w 127 [] (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11] (b 257
        (w 383 [3,7] l) (w 383 [3,7,17] (b 383 (w 431 [7] l) (w 431 [7] l))))) (w 257 [3,5,11] (b 257 (w 383 [7,17] l)
        (w 383 [7,17] l))))) (w 191 [3,7,11] (b 191 (w 257 [3,5] (b 257 (w 383 [3,7] l) (w 383 [3,7,17] l))) (w 257
        [3,5] (b 257 (w 383 [7,17] l) (w 383 [7,17] l))))))) (w 127 [] (b 127 (w 191 [3,7,11] (b 191 (w 257 [3,5,11] (b
        257 (w 383 [3,7,17] (b 383 (w 431 [] l) (w 431 [] l))) (w 383 [3,7,17] (b 383 (w 431 [] l) (w 431 [] l))))) (w
        257 [3,5,11] (b 257 (w 383 [7,17] l) (w 383 [7,17] l))))) (w 191 [3,7,11] (b 191 (w 257 [3,5] (b 257 (w 383
        [3,7,17] l) (w 383 [3,7,17] l))) (w 257 [3,5] (b 257 (w 383 [7,17] l) (w 383 [7,17] l))))))))))))
      exact run t [11,43] [71,53,5,7,13,17,19,103,617,398581,23,31,47] 13 (by decide +kernel)
        hX (by decide) (keepAbsent h71 (keepAbsent h53 hY)) hN

-- e13_no53 uses 27 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e13_no53 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*32768*∏ p ∈ P, (p+1) = 2^(m+1)*19683*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(9+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([11,43,47] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([5,7,13,17,19,103,617,398581,23,31,53] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 13 → p ∈ ([11,43,47] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 9) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 13 → p ∈ X) : ∀ p ∈ P, p < 13 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h71 : 71 ∈ P
  ·
    by_cases h107 : 107 ∈ P
    ·
      by_cases h127 : 127 ∈ P
      ·
        by_cases h191 : 191 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,11] (w 257 [3,11] (b 257 (w 283 [] (b 283 (w 565 [3,7] (w 751 [5] (b
            751 (w 1501 [3,5,7,13] (w 3001 [3,19,23,29,31] l)) (w 1501 [3,5,7,13] (w 3001 [3,23,29,31] l))))) (w 565 [3,7]
            (w 751 [3] (b 751 (w 1501 [3,5,7,13] l) (w 1501 [3,5,7,13] l)))))) (w 281 [] (b 281 (w 283 [] (b 283 (w 565
            [3,7] (w 1123 [3,5,7] (b 1123 (w 2245 [3,5,23,29] l) (w 2245 [3,5,23,29] l)))) (w 565 [3,7] (w 1123 [3,5,7] (b
            1123 (w 2245 [3,5,23,29] l) (w 2245 [3,5,23,29] l)))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 751 [3,5,7] (b
            751 (w 1501 [3,5,7] (w 1531 [3,19] (b 1531 (w 3061 [3,5,23,29,31] l) (w 3061 [3,5,23,29,31] l)))) (w 1501
            [3,5,7] (w 1531 [3] (b 1531 (w 3061 [3,5,23,29,31] l) (w 3061 [3,5,23,29,31] l)))))) (w 563 [3,5,7] (b 563 (w
            1125 [3,5,7] (w 2249 [3,5,23,29] l)) (w 641 [5] (b 641 (w 751 [3] (b 751 (w 1501 [3,5,7] (w 3001 [3,11,19,23,31]
            l)) (w 1501 [3,5,7] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19] (w 3041 [3,23,29,31] l)) (w 1031
            [3,5,7,13] (b 1031 (w 2061 [3,19,23,29] l) (w 1283 [3,5] (b 1283 (w 2565 [3,5,19,23,31] l) (w 1523 [5,19] (b
            1523 l (w 1697 [3,5] l))))))))) (w 761 [] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] (b 1031 (w 2061 [3,23,29]
            l) (w 1283 [3,5,7] (b 1283 (w 2565 [3,5,23,31] l) (w 1523 [3,5] l))))))))))))))) (w 383 [3,7] (b 383 (w 751
            [3,7] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 1125 [3,5,7] l) (w 641 [3] (b 641
            (w 751 [3] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19]
            l) (w 1031 [3,5,7,13,23] (b 1031 (w 2061 [3,5,19,23,29] l) (w 1283 [5] l))))) (w 761 [] (b 761 (w 1521 [3,5,7]
            l) (w 1031 [3,5,7,13,23] (b 1031 (w 2061 [3,5,23,29] l) (w 1283 [5,7] l)))))))))))))))))))))))
          exact run t [191,127,107,71,11,43,47] [5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h191 (keepPresent h127 (keepPresent h107 (keepPresent h71 hX)))) (by decide) hY (more (y := 191) (more (y := 127) (more (y := 107) (more (y := 71) hN))))
        ·
          by_cases h257 : 257 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,11] (w 281 [3,11] (b 281 (w 283 [] (b 283 (w 565 [3,7] (w 1123 [3,5,13]
              (b 1123 (w 2245 [3,23,29] l) (w 2245 [3,23,29] l)))) (w 565 [3,7] (w 1123 [3,5,13] l)))) (w 283 [] (b 283 (w 383
              [3] (b 383 (w 751 [3,5,7] (b 751 (w 1501 [3,5,13] (w 1531 [19] (b 1531 (w 3061 [3,23,29,31] l) (w 3061
              [3,23,29,31] l)))) (w 1501 [3,5,13] l))) (w 563 [3,7] (b 563 (w 1125 [3,5,13] (w 2249 [3,23,29] l)) (w 641 [5]
              (b 641 (w 751 [] (b 751 (w 1501 [3,5,13] l) (w 1501 [3,5,13] l))) (w 751 [] (b 751 (w 761 [] (b 761 (w 1521
              [3,13,19] l) (w 1283 [3,5,13] l))) (w 761 [] (b 761 (w 1521 [3,13] l) (w 1283 [3,5,7,13] l))))))))))) (w 383 [3]
              (b 383 (w 751 [3,7] (b 751 (w 1501 [3,5,13] l) (w 1501 [3,5,13] l))) (w 563 [3,5,7] (b 563 (w 1125 [3,5,13] l)
              (w 641 [3] (b 641 (w 751 [] (b 751 (w 1501 [3,5,13] l) (w 1501 [3,5,13] l))) (w 751 [] (b 751 (w 761 [] (b 761
              (w 1521 [3,5,13,19] l) (w 1283 [3,5,13,23] l))) (w 761 [] (b 761 (w 1521 [3,5,13] l) (w 1283 [3,5,7,13,23]
              l)))))))))))))))))))
            exact run t [257,127,107,71,11,43,47] [191,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
              (keepPresent h257 (keepPresent h127 (keepPresent h107 (keepPresent h71 hX)))) (by decide) (keepAbsent h191 hY) (more (y := 257) (more (y := 127) (more (y := 107) (more (y := 71) hN))))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3] (w 283 [3,11] (b 283 (w 383 [7] (b 383 (w 765 [3,5,7] (w 1123 [3,5] (b
                1123 (w 1531 [3,5] l) (w 1531 [3,5] l)))) (w 641 [3,5,7] (b 641 (w 1123 [3,5] l) (w 761 [3] (b 761 (w 1123 [3]
                l) (w 1031 [3,5,13] (b 1031 (w 1123 [] l) (w 1123 [] (b 1123 (w 1283 [3] l) (w 1283 [3] l))))))))))) (w 383 [7]
                (b 383 (w 765 [3,7] (w 1123 [3,5] l)) (w 641 [3,5,7] (b 641 (w 1123 [3,5] l) (w 761 [3] (b 761 (w 1123 [3] l) (w
                1031 [3,5,13,23] l)))))))))))))
              exact run t [281,127,107,71,11,43,47] [257,191,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h127 (keepPresent h107 (keepPresent h71 hX)))) (by decide) (keepAbsent h257 (keepAbsent h191 hY)) (more (y := 281) (more (y := 127) (more (y := 107) (more (y := 71) hN))))
            ·
              by_cases h283 : 283 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 383 [3,7,11] (b 383 (w 563 [3,5,7] (b 563 (w 1125 [3,5] (w 1531
                  [3,5] l)) (w 641 [5] (b 641 (w 751 [3] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l))) (w 751 [3] (b 751 (w 761 [] (b
                  761 (w 1521 [3,5,19] l) (w 1031 [3,5,13] (b 1031 (w 1531 [3,19] l) (w 1283 [3] (b 1283 l (w 1523 [5,19] l)))))))
                  (w 761 [] (b 761 (w 1521 [3,5] l) (w 1031 [3,5,13] (b 1031 (w 1531 [3] l) (w 1283 [3,7] l))))))))))) (w 563
                  [3,5,7] (b 563 (w 641 [5] (b 641 (w 1281 [3,5] l) (w 761 [3] (b 761 (w 1521 [3,5] l) (w 1031 [3,5,13] l))))) (w
                  641 [5] (b 641 (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19] l) (w 1031 [3,5,13] (b 1031 l (w 1523
                  [3,5,19] l))))) (w 761 [] (b 761 (w 1521 [3,5] l) (w 1031 [3,5,13] l))))) (w 751 [3] (b 751 (w 761 [] (b 761 (w
                  1031 [3,13] (b 1031 l (w 1283 [3] l))) (w 773 [13] (b 773 (w 1545 [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1283 [3]
                  l) (w 1151 [3] l))))))) (w 761 [] (b 761 (w 1031 [3,13] l) (w 773 [13] (b 773 (w 1545 [3,5] l) (w 1031 [3,5]
                  l)))))))))))))))))
                exact run t [283,127,107,71,11,43,47] [281,257,191,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h283 (keepPresent h127 (keepPresent h107 (keepPresent h71 hX)))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 hY))) (more (y := 283) (more (y := 127) (more (y := 107) (more (y := 71) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 383 [3,7,11] (b 383 (w 563 [3,5,7] (b 563 (w 1125 [3,5] l) (w
                  641 [3] (b 641 (w 751 [3] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521
                  [3,5,19] l) (w 1031 [3,5,13,23] (b 1031 l (w 1283 [5] l))))) (w 761 [] (b 761 (w 1521 [3,5] l) (w 1031
                  [3,5,13,23] l))))))))) (w 563 [3,5,7] (b 563 (w 641 [3] (b 641 (w 1281 [3,5] l) (w 761 [3] (b 761 (w 1521 [3,5]
                  l) (w 1031 [3,5,13,23] l))))) (w 641 [3,5] (b 641 (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19] l) (w 1031
                  [3,5,13,23] l))) (w 761 [] (b 761 (w 1521 [3,5] l) (w 1031 [3,5,13,23] l))))) (w 751 [3] (b 751 (w 761 [] (b 761
                  (w 1031 [3,13,23] l) (w 773 [13] (b 773 l (w 1031 [3,5,23] l))))) (w 761 [] (b 761 (w 1031 [3,13,23] l) (w 773
                  [13] (b 773 l (w 1031 [3,5,23] l)))))))))))))))))
                exact run t [127,107,71,11,43,47] [283,281,257,191,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h127 (keepPresent h107 (keepPresent h71 hX))) (by decide) (keepAbsent h283 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 hY)))) (more (y := 127) (more (y := 107) (more (y := 71) hN)))
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,11] (b 191 (w 257 [3] (b 257 (w 283 [] (b 283 (w 565 [3,7] (w 751 [5]
          (b 751 (w 1501 [3,7,13] l) (w 1501 [3,7,13] l)))) (w 565 [3,7] (w 751 [3] l)))) (w 281 [] (b 281 (w 283 [] (b
          283 (w 565 [3,7] (w 1123 [3,5,7] l)) (w 565 [3,7] (w 1123 [3,7] l)))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w
          751 [3,5,7] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [5,7] (b 563 (w 1125 [3,5,7] l) (w 641 [5] (b
          641 (w 751 [3] l) (w 751 [3] (b 751 (w 1031 [3,7,13] l) (w 1031 [3,7,13] l))))))))) (w 383 [3,7] (b 383 (w 751
          [3,7] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [5,7] (b 563 (w 1125 [3,7] l) (w 641 [3] (b 641 l (w
          751 [3] l))))))))))))) (w 257 [3] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w 565 [3,7] (w 1123 [3,5,13] l)) (w
          565 [3,7] l))) (w 283 [] (b 283 (w 383 [3] (b 383 (w 751 [3,5,7] l) (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w
          641 [5] (b 641 l (w 751 [] l))))))) (w 383 [3] (b 383 (w 751 [3,7] l) (w 563 [3,5,7] l))))))) (w 281 [] (b 281
          (w 283 [] (b 283 (w 383 [7] (b 383 (w 765 [3,5,7] l) (w 641 [3,5,7] l))) (w 383 [7] (b 383 (w 765 [3,7] l) (w
          641 [3,5,7] l))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [5,7] (b 563 (w 1125 [3,5] l) (w 641 [5] (b 641
          (w 751 [3] l) (w 751 [3] l))))) (w 563 [5,7] (b 563 (w 641 [5] l) (w 641 [5] l))))) (w 383 [3,7] (b 383 (w 563
          [5,7] (b 563 (w 1125 [3] l) (w 641 [3] l))) (w 563 [5,7] l))))))))))))))
        exact run t [107,71,11,43,47] [127,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
          (keepPresent h107 (keepPresent h71 hX)) (by decide) (keepAbsent h127 hY) (more (y := 107) (more (y := 71) hN))
    ·
      by_cases h127 : 127 ∈ P
      ·
        by_cases h191 : 191 ∈ P
        ·
          by_cases h257 : 257 ∈ P
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 283 [3,11] (b 283 (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761 (w
                1123 [3,7,13] (b 1123 (w 1531 [3] (b 1531 (w 3061 [3,5,17,23,31] l) (w 3061 [3,5,17,23,31] l))) (w 1531 [3] l)))
                (w 1123 [3,5,7,13] (b 1123 (w 1523 [3,5] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23,31] l) (w 3061 [3,5,23,31]
                l))) (w 1531 [3] (b 1531 (w 1697 [5,23] (b 1697 l (w 3061 [3,5,11,23,29,31] l))) (w 1697 [5,23] l))))) (w 1523
                [3,5] (b 1523 l (w 1531 [3] l))))))) (w 761 [3,5,7] (b 761 (w 1123 [3,7,13] (b 1123 (w 1697 [3,5,23] l) (w 1697
                [3,5,23] l))) (w 1123 [3,5,7,13] (b 1123 (w 1151 [3,5] (b 1151 (w 2301 [3,5,23,31] l) (w 1523 [] l))) (w 1151
                [3,5] (b 1151 (w 2301 [3,23,31] l) (w 1523 [] l))))))))) (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761 (w 1123
                [3,7,13] (b 1123 (w 1531 [3,5] l) (w 1531 [3,5] l))) (w 1123 [3,5,7,13,23] (b 1123 (w 1523 [5] l) (w 1523 [5]
                l))))) (w 761 [3,5,7] (b 761 (w 1123 [3,7,13,23] l) (w 1123 [3,5,7,13,23] l)))))))))))
              exact run t [281,257,191,127,71,11,43,47] [107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h257 (keepPresent h191 (keepPresent h127 (keepPresent h71 hX))))) (by decide) (keepAbsent h107 hY) (more (y := 281) (more (y := 257) (more (y := 191) (more (y := 127) (more (y := 71) hN)))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 283 [3,5,11] (b 283 (w 383 [3,7] (b 383 (w 563 [3,7] (b 563 (w
                761 [5] (b 761 (w 1521 [3,7,13] l) (w 1521 [3,5,7,13] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521
                [3,5,7,13,19] l) (w 1151 [3,5,7,13] (b 1151 (w 1531 [3,19] l) (w 1523 [19] l))))) (w 761 [] (b 761 (w 1521
                [3,5,7,13] l) (w 1151 [3,5,7,13] (b 1151 (w 1531 [3] l) (w 1523 [3] l))))))))) (w 431 [] (b 431 (w 751 [3,5,7]
                (b 751 (w 1501 [3,5,7,13] l) (w 1501 [3,5,7,13] l))) (w 563 [3,7] (b 563 (w 761 [5] (b 761 (w 1521 [3,5,7,13] l)
                (w 1151 [3,5,7,13] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1151 [3,5,7,13] (b 1151 l (w 1697 [3,5,19,23] l)))
                (w 863 [7,13] (b 863 (w 1725 [3,5,13,19] l) (w 1151 [3,5,13] (b 1151 l (w 1523 [19] l))))))) (w 761 [] (b 761 (w
                1151 [3,5,7,13] l) (w 863 [5,7,13] (b 863 (w 1725 [3,5,13] l) (w 1151 [3,5,7,13] l))))))))))))) (w 383 [3,7] (b
                383 (w 563 [3,5,7] (b 563 (w 761 [3] (b 761 (w 1521 [3,5,7,13] l) (w 1521 [3,5,7,13,23] l))) (w 751 [3,5] (b 751
                (w 761 [] (b 761 (w 1521 [3,5,7,13,19,23] l) (w 1151 [3,5,7,13,23] l))) (w 761 [] (b 761 (w 1521 [3,5,7,13,23]
                l) (w 1151 [3,5,7,13,23] l))))))) (w 431 [5] (b 431 (w 751 [3,7] (b 751 (w 1501 [3,5,7,13] l) (w 1501 [3,5,7,13]
                l))) (w 563 [3,7] (b 563 (w 761 [3,5] (b 761 (w 1521 [3,5,7,13,23] l) (w 1151 [3,5,7,13,23] l))) (w 751 [3,5] (b
                751 (w 761 [] (b 761 (w 1151 [3,5,7,13,23] l) (w 863 [7,13,23] (b 863 l (w 1151 [3,5,13] l))))) (w 761 [] (b 761
                (w 1151 [3,5,7,13,23] l) (w 863 [5,7,13,23] (b 863 l (w 1151 [3,5,7,13] l)))))))))))))))))))
              exact run t [257,191,127,71,11,43,47] [281,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h257 (keepPresent h191 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h281 (keepAbsent h107 hY)) (more (y := 257) (more (y := 191) (more (y := 127) (more (y := 71) hN))))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 283 [3,5,11] (b 283 (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761
                (w 1031 [3,7,13] (b 1031 (w 1123 [] (b 1123 (w 1531 [3] l) (w 1531 [3] l))) (w 1123 [] (b 1123 (w 1531 [3,5] l)
                (w 1531 [3,5] l))))) (w 773 [3,7,13] (b 773 (w 1123 [3,5] l) (w 1031 [3,5] (b 1031 (w 1123 [] (b 1123 (w 1523
                [3,5] l) (w 1523 [3,5] l))) (w 1123 [] (b 1123 (w 1151 [3,5] (b 1151 (w 1531 [3,5] l) (w 1523 [5] l))) (w 1151
                [3,5] (b 1151 (w 1531 [3,5] l) (w 1523 [5] l))))))))))) (w 431 [] (b 431 (w 861 [3,5,7] (w 1123 [3,5] l)) (w 761
                [3,5,7] (b 761 (w 773 [7,13] (b 773 (w 1123 [3] l) (w 1031 [3] (b 1031 l (w 1123 [] l))))) (w 773 [7,13] (b 773
                (w 1123 [3,5] l) (w 863 [] (b 863 (w 1123 [3,5] l) (w 1031 [3,5] (b 1031 (w 1123 [] l) (w 1123 [] l)))))))))))))
                (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761 (w 1031 [3,7,13,23] l) (w 773 [3,7,13] (b 773 (w 1123 [3,5] l) (w 1031
                [3,5,23] (b 1031 l (w 1123 [] l))))))) (w 431 [5] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] (b 761 (w 773 [7,13] (b
                773 l (w 1031 [3,23] l))) (w 773 [7,13] (b 773 (w 1123 [3,5,23] l) (w 863 [23] (b 863 l (w 1031 [3,5]
                l)))))))))))))))))
              exact run t [281,191,127,71,11,43,47] [257,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h191 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h257 (keepAbsent h107 hY)) (more (y := 281) (more (y := 191) (more (y := 127) (more (y := 71) hN))))
            ·
              by_cases h283 : 283 ∈ P
              ·
                by_cases h383 : 383 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 431 [] (b 431 (w 751 [3,5,7] (b 751 (w 1501
                    [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,7,13] (b 1031 (w 1531 [3]
                    l) (w 1531 [3,5] l))) (w 773 [3,7,13] (b 773 (w 1531 [3,5] l) (w 1031 [3,5] (b 1031 (w 1523 [3,5] l) (w 1151
                    [3,5] l))))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [3,7,13] (b 773 (w 1531 [3,19] l) (w 1031 [3] (b 1031
                    (w 1531 [3,5,19] l) (w 1151 [3,5] (b 1151 l (w 1531 [3,5,19] l))))))) (w 773 [3,7,13] (b 773 (w 1523 [3,5,19] l)
                    (w 863 [] (b 863 (w 1531 [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1151 [3,5] (b 1151 l (w 1523 [19] l))) (w 1151
                    [3,5] (b 1151 (w 1523 [5,19] l) (w 1523 [5,19] l))))))))))) (w 761 [] (b 761 (w 773 [3,7,13] (b 773 (w 1531 [3]
                    l) (w 1031 [3,5] (b 1031 (w 1531 [3,5,7] l) (w 1151 [3,5,7] l))))) (w 773 [3,7,13] (b 773 (w 1523 [3,5,7] l) (w
                    863 [5] (b 863 (w 1531 [3,5] l) (w 1031 [3,5] (b 1031 (w 1151 [3,5,7] l) (w 1151 [3,5,7] l))))))))))))))))))))
                  exact run t [383,283,191,127,71,11,43,47] [281,257,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h283 (keepPresent h191 (keepPresent h127 (keepPresent h71 hX))))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY))) (more (y := 383) (more (y := 283) (more (y := 191) (more (y := 127) (more (y := 71) hN)))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 385 [3,5,7,11,17] (w 431 [] (b 431 (w 563 [3,5,7] (b 563 (w
                    1125 [3,5,7] l) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19] l) (w 1031 [3,5,7,13] l))) (w 761 [] (b
                    761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] l))))))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 773 [7,13] (b
                    773 (w 1545 [3] l) (w 1031 [3] l))) (w 773 [7,13] (b 773 (w 1523 [3,5] l) (w 863 [] (b 863 l (w 1031 [3,5]
                    l))))))) (w 647 [5] (b 647 (w 751 [3] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 751 [3] (b 751 (w 761 []
                    (b 761 (w 773 [7,13] (b 773 (w 1545 [3,5,19] l) (w 863 [] (b 863 (w 1725 [3,5,19] l) (w 1031 [3] (b 1031 l (w
                    1151 [3,5] l))))))) (w 773 [7,13] (b 773 (w 1151 [3,5] l) (w 863 [] (b 863 (w 1031 [3,5] l) (w 1031 [3,5] (b
                    1031 l (w 1151 [3,5] l))))))))) (w 761 [] (b 761 (w 773 [7,13] (b 773 (w 1545 [3,5,7] l) (w 863 [5] (b 863 l (w
                    1031 [3] l))))) (w 773 [7,13] (b 773 (w 1151 [3,5,7] l) (w 863 [5] (b 863 (w 1031 [3,5] l) (w 1031 [3,5]
                    l))))))))))))))))))))
                  exact run t [283,191,127,71,11,43,47] [383,281,257,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                    (keepPresent h283 (keepPresent h191 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY)))) (more (y := 283) (more (y := 191) (more (y := 127) (more (y := 71) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 383 [3,5,7,11,17] (b 383 (w 431 [5] (b 431 (w 751 [3,7] (b
                  751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,7,13,23] l) (w
                  773 [3,7,13] (b 773 (w 1531 [3,5] l) (w 1031 [3,5,23] l))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773
                  [3,7,13] (b 773 (w 1531 [3,5,19] l) (w 1031 [3,23] l))) (w 773 [3,7,13] (b 773 (w 1523 [3,5,19,23] l) (w 863
                  [23] (b 863 (w 1531 [3,5,19] l) (w 1031 [3,5] l))))))) (w 761 [] (b 761 (w 773 [3,7,13] (b 773 (w 1531 [3,5] l)
                  (w 1031 [3,5,23] l))) (w 773 [3,7,13] (b 773 (w 1523 [3,5,7,23] l) (w 863 [5,23] (b 863 l (w 1031 [3,5]
                  l))))))))))))) (w 431 [5] (b 431 (w 563 [3,5,7] (b 563 (w 1125 [3,5,7] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w
                  1521 [3,5,7,19] l) (w 1031 [3,5,7,13,23] l))) (w 761 [] (b 761 l (w 1031 [3,5,7,13,23] l))))))) (w 563 [3,5,7]
                  (b 563 (w 761 [3,5] (b 761 (w 773 [7,13] (b 773 l (w 1031 [3,23] l))) (w 773 [7,13] (b 773 l (w 863 [23] l)))))
                  (w 647 [3,5] (b 647 (w 751 [3] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w 773 [7,13] (b 773 l (w 863 [23] (b 863 l
                  (w 1031 [3] l))))) (w 773 [7,13] (b 773 (w 1151 [3,5,23] l) (w 863 [23] (b 863 l (w 1031 [3,5] l))))))) (w 761
                  [] (b 761 (w 773 [7,13] (b 773 l (w 863 [5,23] l))) (w 773 [7,13] (b 773 l (w 863 [5,23] (b 863 l (w 1031 [3,5]
                  l)))))))))))))))))))))
                exact run t [191,127,71,11,43,47] [283,281,257,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h191 (keepPresent h127 (keepPresent h71 hX))) (by decide) (keepAbsent h283 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY)))) (more (y := 191) (more (y := 127) (more (y := 71) hN)))
        ·
          by_cases h257 : 257 ∈ P
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 283 [3,5,11] (b 283 (w 383 [7] (b 383 (w 761 [3,5,7] (b 761 (w
                1123 [3,13] l) (w 1123 [3,5,13] l))) (w 431 [] (b 431 (w 861 [3,5,7] l) (w 761 [3,5,7] (b 761 (w 1123 [3,13] l)
                (w 863 [13] (b 863 l (w 1123 [3,5,13] l))))))))) (w 383 [7] (b 383 (w 761 [3,5,7] (b 761 (w 1123 [3,13,23] l) (w
                1123 [3,5,13,23] l))) (w 431 [5] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] (b 761 l (w 863 [13,23] l)))))))))))))
              exact run t [281,257,127,71,11,43,47] [191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h257 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h191 (keepAbsent h107 hY)) (more (y := 281) (more (y := 257) (more (y := 127) (more (y := 71) hN))))
            ·
              by_cases h283 : 283 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [7,11] (w 383 [3,5,7,11,17] (b 383 (w 431 [] (b 431 (w 751 [3,5,7] (b 751
                  (w 1501 [3,5,13] l) (w 1501 [3,5,13] l))) (w 563 [3,7] (b 563 (w 761 [5] (b 761 (w 1521 [3,13] l) (w 1151
                  [3,5,13] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1151 [3,13] l) (w 863 [3,13] (b 863 (w 1531 [3,5,13,19] l)
                  (w 1151 [3,5,13] l))))) (w 761 [] (b 761 (w 1151 [3,5,7,13] l) (w 863 [3,5,13] (b 863 l (w 1151 [3,5,7,13]
                  l))))))))))) (w 431 [] (b 431 (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521
                  [3,13,19] l) (w 1521 [3,5,13,19] l))) (w 761 [] (b 761 l (w 1521 [3,5,7,13] l))))))) (w 563 [3,7] (b 563 (w 761
                  [5] (b 761 (w 1151 [3,13] l) (w 863 [13] l))) (w 647 [5] (b 647 (w 751 [] l) (w 751 [] (b 751 (w 761 [] (b 761
                  (w 863 [13] (b 863 l (w 1151 [3,13] l))) (w 863 [13] (b 863 l (w 1151 [3,5,13] l))))) (w 761 [] (b 761 (w 863
                  [5,13] l) (w 863 [5,13] (b 863 l (w 1151 [3,5,7,13] l)))))))))))))))))))
                exact run t [283,257,127,71,11,43,47] [281,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h283 (keepPresent h257 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h281 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 283) (more (y := 257) (more (y := 127) (more (y := 71) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 383 [3,5,7,11,17] (b 383 (w 431 [5] (b 431 (w 751 [3,7] l) (w
                  563 [3,7] (b 563 (w 761 [3,5] (b 761 (w 1521 [3,5,13,23] l) (w 1151 [3,5,13,23] l))) (w 751 [3,5] (b 751 (w 761
                  [] (b 761 (w 1151 [3,5,13,23] l) (w 863 [3,13,23] (b 863 l (w 1151 [3,5,13] l))))) (w 761 [] (b 761 (w 1151
                  [3,5,7,13,23] l) (w 863 [3,5,13,23] l))))))))) (w 431 [5] (b 431 (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w 751
                  [3] l))) (w 563 [3,7] (b 563 (w 761 [3,5] l) (w 647 [3,5] (b 647 l (w 751 [] l)))))))))))))
                exact run t [257,127,71,11,43,47] [283,281,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h257 (keepPresent h127 (keepPresent h71 hX))) (by decide) (keepAbsent h283 (keepAbsent h281 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 257) (more (y := 127) (more (y := 71) hN)))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 283 [3,5,11] (b 283 (w 383 [7,17] (b 383 (w 431 [] (b 431 (w
                861 [3,5,7] (w 1123 [3,5] l)) (w 761 [3,5,7] (b 761 (w 773 [3,13] (b 773 l (w 1031 [3] l))) (w 773 [3,13] (b 773
                (w 1123 [3,5] l) (w 863 [] (b 863 l (w 1031 [3,5] l))))))))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7]
                (b 647 l (w 761 [3] (b 761 (w 773 [13] (b 773 l (w 863 [] l))) (w 773 [13] (b 773 l (w 863 [] l))))))))))) (w
                383 [7,17] (b 383 (w 431 [5] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] (b 761 (w 773 [3,13] (b 773 l (w 1031 [3,23]
                l))) (w 773 [3,13] (b 773 l (w 863 [23] l))))))) (w 431 [5] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] (b 647 l (w
                761 [3] l)))))))))))))
              exact run t [281,127,71,11,43,47] [257,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h127 (keepPresent h71 hX))) (by decide) (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 281) (more (y := 127) (more (y := 71) hN)))
            ·
              by_cases h283 : 283 ∈ P
              ·
                by_cases h383 : 383 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 385 [3,5,7,11,17] (w 431 [] (b 431 (w 563 [3,5,7] (b 563 (w
                    1125 [3,5] l) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19] l) (w 1031 [3,5,13] l))) (w 761 [] (b 761 (w
                    1521 [3,5] l) (w 1031 [3,5,13] l))))))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 773 [3,13] (b 773 l (w 1031
                    [3] l))) (w 773 [3,13] (b 773 l (w 863 [] (b 863 l (w 1031 [3,5] l))))))) (w 647 [5] (b 647 (w 751 [3] l) (w 751
                    [3] (b 751 (w 761 [] (b 761 (w 773 [3,13] (b 773 (w 1531 [3,19] l) (w 863 [] (b 863 l (w 1031 [3] l))))) (w 773
                    [3,13] (b 773 (w 1151 [3,5] l) (w 863 [] (b 863 l (w 1031 [3,5] l))))))) (w 761 [] (b 761 (w 773 [3,13] (b 773 l
                    (w 863 [5] (b 863 l (w 1031 [3] l))))) (w 773 [3,13] (b 773 (w 1151 [3,5,7] l) (w 863 [5] (b 863 l (w 1031 [3,5]
                    l))))))))))))))))))))
                  exact run t [383,283,127,71,11,43,47] [281,257,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h283 (keepPresent h127 (keepPresent h71 hX)))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 383) (more (y := 283) (more (y := 127) (more (y := 71) hN))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 385 [3,5,7,11,17] (w 431 [] (b 431 (w 563 [3,5,7] (b 563 (w
                    761 [3,5] l) (w 751 [3,5] l))) (w 563 [3,5,7] (b 563 (w 647 [5] (b 647 l (w 761 [3] (b 761 l (w 773 [13] (b 773
                    l (w 863 [] l))))))) (w 647 [5] (b 647 l (w 751 [3] (b 751 (w 761 [] (b 761 (w 773 [13] (b 773 l (w 863 [] l)))
                    (w 773 [13] (b 773 l (w 863 [] l))))) (w 761 [] (b 761 (w 773 [13] (b 773 l (w 863 [5] l))) (w 773 [13] (b 773 l
                    (w 863 [5] l))))))))))))))))))
                  exact run t [283,127,71,11,43,47] [383,281,257,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                    (keepPresent h283 (keepPresent h127 (keepPresent h71 hX))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))))) (more (y := 283) (more (y := 127) (more (y := 71) hN)))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 383 [3,5,7,11,17] (b 383 (w 431 [5] (b 431 (w 563 [3,5,7] (b
                  563 (w 1125 [3,5] l) (w 751 [3] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 l (w 773 [3,13] l))) (w 647 [3,5]
                  (b 647 l (w 751 [3] (b 751 (w 761 [] (b 761 (w 773 [3,13] (b 773 l (w 863 [23] l))) (w 773 [3,13] (b 773 l (w
                  863 [23] l))))) (w 761 [] (b 761 l (w 773 [3,13] (b 773 l (w 863 [5,23] l))))))))))))) (w 431 [5] (b 431 (w 563
                  [3,5,7] (b 563 (w 761 [3] l) (w 751 [3,5] l))) (w 563 [3,5,7] (b 563 (w 647 [3,5] (b 647 l (w 761 [3] l))) (w
                  647 [3,5] (b 647 l (w 751 [3] l)))))))))))))
                exact run t [127,71,11,43,47] [283,281,257,191,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
                  (keepPresent h127 (keepPresent h71 hX)) (by decide) (keepAbsent h283 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))))) (more (y := 127) (more (y := 71) hN))
      ·
        by_cases h191 : 191 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w 383
            [3,7] (b 383 (w 765 [3,5,7] (w 1123 [3,13] l)) (w 765 [3,5,7] l))) (w 383 [3,7] (b 383 (w 765 [3,5,7] l) (w 765
            [3,5,7] l))))) (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 563 [3,7] (b 563 (w 1125 [3,5,7,13] l) (w 751 [5] (b 751
            (w 1151 [3,5,7,13] l) (w 1151 [3,5,7,13] l))))) (w 431 [] (b 431 (w 751 [3,5,7] l) (w 563 [3,7] (b 563 (w 1125
            [3,5,7,13] l) (w 751 [5] l))))))) (w 383 [3,7] (b 383 (w 563 [3,5,7] (b 563 (w 1125 [3,7,13,23] l) (w 751 [3,5]
            l))) (w 431 [5] (b 431 (w 751 [3,7] l) (w 563 [3,7] (b 563 (w 1125 [3,5,7,13,23] l) (w 751 [3,5] l))))))))))) (w
            281 [] (b 281 (w 283 [] (b 283 (w 383 [3,7] (b 383 (w 765 [3,5,7] (w 773 [3,13] l)) (w 431 [] (b 431 (w 861
            [3,5,7] l) (w 773 [3,5,7,13] l))))) (w 383 [3,7] (b 383 (w 765 [3,5,7] l) (w 431 [5] (b 431 (w 861 [3,7] l) (w
            773 [3,5,7,13] l))))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 (w 751 [3,5,7] l) (w 563 [5,7]
            (b 563 (w 773 [3,5,7,13] l) (w 751 [3,5] l))))) (w 431 [] (b 431 (w 563 [5,7] (b 563 l (w 751 [3,5] l))) (w 563
            [5,7] (b 563 (w 773 [3,5,7,13] l) (w 647 [5] (b 647 l (w 751 [3] l))))))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b
            431 (w 751 [3,7] l) (w 563 [5,7] (b 563 (w 773 [3,5,7,13] l) (w 751 [3,5] l))))) (w 431 [5] (b 431 (w 563 [5,7]
            l) (w 563 [5,7] (b 563 (w 773 [3,5,7,13] l) (w 647 [3,5] l)))))))))))))))))
          exact run t [191,71,11,43,47] [127,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h191 (keepPresent h71 hX)) (by decide) (keepAbsent h127 (keepAbsent h107 hY)) (more (y := 191) (more (y := 71) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 283 [] (b 283 (w 383 [7]
            (b 383 (w 765 [3,5,7] l) (w 431 [] (b 431 (w 861 [3,5,7] l) (w 861 [3,5,7,13] l))))) (w 383 [7] (b 383 (w 765
            [3,5,7] l) (w 431 [5] (b 431 l (w 861 [3,5,7,13,23] l))))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 []
            (b 431 (w 751 [3,5,7] l) (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w 751 [5] l))))) (w 431 [] (b 431 (w 563 [3,7]
            l) (w 563 [3,7] (b 563 l (w 647 [5] l))))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 (w 751 [3,7] l) (w 563
            [3,7] (b 563 l (w 751 [3,5] l))))) (w 431 [5] (b 431 (w 563 [3,7] l) (w 563 [3,7] l))))))))) (w 281 [] (b 281 (w
            283 [] (b 283 (w 383 [7,17] (b 383 (w 431 [] (b 431 (w 861 [3,5,7] l) (w 773 [3,5,7,13] l))) (w 431 [] (b 431 (w
            861 [3,5,7,13] l) (w 647 [3,5,7] l))))) (w 383 [7,17] (b 383 (w 431 [5] (b 431 (w 861 [3,7] l) (w 773 [3,5,7,13]
            l))) (w 431 [5] (b 431 l (w 647 [3,5,7] l))))))) (w 283 [] (b 283 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 (w 563
            [5,7] l) (w 563 [5,7] (b 563 (w 773 [3,5,13] l) (w 647 [5] l))))) (w 431 [] (b 431 (w 563 [5,7] l) (w 563 [5,7]
            (b 563 l (w 647 [5] l))))))) (w 383 [3,7,17] (b 383 (w 431 [5] (b 431 (w 563 [5,7] l) (w 563 [5,7] l))) (w 431
            [5] (b 431 (w 563 [5,7] l) (w 563 [5,7] l)))))))))))))))
          exact run t [71,11,43,47] [191,127,107,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h71 hX) (by decide) (keepAbsent h191 (keepAbsent h127 (keepAbsent h107 hY))) (more (y := 71) hN)
  ·
    by_cases h107 : 107 ∈ P
    ·
      by_cases h127 : 127 ∈ P
      ·
        by_cases h191 : 191 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [3] (b 383 (w 765
            [3,7] (w 1123 [3,5,13] l)) (w 641 [3,7] (b 641 (w 1123 [3,5,7,13] l) (w 761 [] l))))) (w 383 [3,7] (b 383 (w 563
            [3,7] (b 563 (w 1125 [3,5,7,13] l) (w 641 [] (b 641 (w 751 [] l) (w 751 [] (b 751 (w 761 [] (b 761 (w 1521
            [3,7,13,19] l) (w 1283 [3,5,7,13] l))) (w 761 [] (b 761 l (w 1283 [3,5,7,13] l))))))))) (w 563 [3,7] (b 563 (w
            641 [] (b 641 l (w 761 [] l))) (w 641 [5] (b 641 (w 751 [] l) (w 751 [] l))))))))) (w 281 [] (b 281 (w 383 [3,7]
            (b 383 (w 641 [3,5,7] (b 641 (w 1123 [3,5,7] l) (w 761 [3] l))) (w 641 [3,5,7] (b 641 (w 761 [3] l) (w 761 [3]
            l))))) (w 383 [3,7] (b 383 (w 563 [3,5,7] (b 563 (w 641 [] (b 641 (w 1281 [3,5,7] l) (w 761 [3] l))) (w 641 [5]
            (b 641 (w 751 [3] l) (w 751 [3] l))))) (w 431 [7] (b 431 (w 751 [3,7] l) (w 563 [3,5,7] (b 563 (w 641 [5] l) (w
            641 [5] (b 641 l (w 751 [3] l)))))))))))))))))
          exact run t [191,127,107,11,43,47] [71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h191 (keepPresent h127 (keepPresent h107 hX))) (by decide) (keepAbsent h71 hY) (more (y := 191) (more (y := 127) (more (y := 107) hN)))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [7] (b 383 (w 641
            [3,7] l) (w 641 [3,5,7] l))) (w 383 [3,7] (b 383 (w 563 [3,7] (b 563 (w 641 [] l) (w 641 [5] l))) (w 431 [7] (b
            431 (w 751 [3,7] l) (w 563 [3,7] (b 563 l (w 641 [5] l))))))))) (w 281 [] (b 281 (w 383 [7] (b 383 (w 641
            [3,5,7] l) (w 431 [7] (b 431 (w 861 [3,7] l) (w 641 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [7] (b 431 (w
            751 [3,7] l) (w 563 [3,5,7] (b 563 (w 641 [5] l) (w 641 [5] l))))) (w 431 [7] (b 431 (w 563 [3,5,7] l) (w 563
            [3,5,7] (b 563 l (w 641 [5] l)))))))))))))))
          exact run t [127,107,11,43,47] [191,71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h127 (keepPresent h107 hX)) (by decide) (keepAbsent h191 (keepAbsent h71 hY)) (more (y := 127) (more (y := 107) hN))
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,7,11] (b 191 (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 383 [3] (b 383 (w
          765 [3,7] l) (w 641 [3,7] l))) (w 383 [3,7] (b 383 (w 563 [3,7] l) (w 563 [3,7] l))))) (w 281 [] (b 281 (w 383
          [3,7] (b 383 (w 641 [3,5,7] l) (w 641 [3,5,7] l))) (w 383 [3,7] (b 383 (w 563 [5,7] l) (w 431 [7] (b 431 l (w
          563 [5,7] l))))))))) (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 383 [7] (b 383 (w 641 [3,7] l) (w 641 [3,5,7] l)))
          (w 383 [3,7] (b 383 (w 563 [3,7] l) (w 431 [7] l))))) (w 281 [] (b 281 (w 383 [7] (b 383 (w 641 [3,5,7] l) (w
          431 [7] l))) (w 383 [3,7,17] (b 383 (w 431 [7] (b 431 l (w 563 [5,7] l))) (w 431 [7] l))))))))))))
        exact run t [107,11,43,47] [127,71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
          (keepPresent h107 hX) (by decide) (keepAbsent h127 (keepAbsent h71 hY)) (more (y := 107) hN)
    ·
      by_cases h127 : 127 ∈ P
      ·
        by_cases h191 : 191 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [3,7,17] (b 383
            (w 431 [] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] l))) (w 431 [] (b 431 (w 761 [3,7] l) (w 647 [3,5,7] l))))) (w
            383 [3,7,17] (b 383 (w 431 [] (b 431 (w 563 [3,7] (b 563 l (w 751 [] l))) (w 563 [3,7] (b 563 (w 761 [5] l) (w
            647 [5] (b 647 l (w 751 [] l))))))) (w 431 [] (b 431 (w 563 [3,7] l) (w 563 [3,5,7] (b 563 (w 647 [5] l) (w 647
            [5] l))))))))) (w 281 [] (b 281 (w 383 [3,7,17] (b 383 (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] (b 647
            l (w 761 [3] l))))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [] (b
            431 (w 563 [3,5,7] (b 563 l (w 751 [3,5] l))) (w 563 [3,5,7] (b 563 (w 647 [5] l) (w 647 [5] (b 647 l (w 751 [3]
            l))))))) (w 431 [] (b 431 (w 563 [3,5,7] l) (w 563 [3,5,7] (b 563 (w 647 [5] l) (w 647 [5] l)))))))))))))))
          exact run t [191,127,11,43,47] [107,71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h191 (keepPresent h127 hX)) (by decide) (keepAbsent h107 (keepAbsent h71 hY)) (more (y := 191) (more (y := 127) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5,11] (b 257 (w 281 [] (b 281 (w 383 [7,17] (b 383 (w
            431 [] (b 431 (w 761 [3,7] l) (w 647 [3,5,7] l))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))))) (w
            383 [3,7,17] (b 383 (w 431 [] (b 431 (w 563 [3,7] l) (w 563 [3,5,7] (b 563 l (w 647 [5] l))))) (w 431 [] (b 431
            (w 563 [3,7] l) (w 563 [3,5,7] l))))))) (w 281 [] (b 281 (w 383 [7,17] (b 383 (w 431 [] (b 431 (w 761 [3,5,7] l)
            (w 647 [3,5,7] l))) (w 431 [] (b 431 (w 761 [3,5,7] l) (w 647 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [] (b
            431 (w 563 [3,5,7] l) (w 563 [3,5,7] (b 563 l (w 647 [5] l))))) (w 431 [] (b 431 (w 563 [3,5,7] l) (w 563
            [3,5,7] l)))))))))))))
          exact run t [127,11,43,47] [191,107,71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
            (keepPresent h127 hX) (by decide) (keepAbsent h191 (keepAbsent h107 (keepAbsent h71 hY))) (more (y := 127) hN)
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [5] (w 97 [3,5] (w 191 [3,7,11] (b 191 (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 383 [3,7,17] (b
          383 (w 431 [] (b 431 l (w 861 [3,5,7,13] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w
          431 [] (b 431 l (w 563 [3,7] l))) (w 431 [] (b 431 l (w 563 [3,5,7] l))))))) (w 281 [] (b 281 (w 383 [3,7,17] (b
          383 (w 431 [] (b 431 l (w 647 [3,5,7] l))) (w 431 [] (b 431 l (w 647 [3,5,7] l))))) (w 383 [3,7,17] (b 383 (w
          431 [] (b 431 l (w 563 [5,7] l))) (w 431 [] (b 431 l (w 563 [5,7] l))))))))) (w 257 [3,5] (b 257 (w 281 [] (b
          281 (w 383 [7,17] (b 383 (w 431 [] l) (w 431 [] l))) (w 383 [3,7,17] (b 383 (w 431 [] (b 431 l (w 563 [3,5,7]
          l))) (w 431 [] l))))) (w 281 [] (b 281 (w 383 [7,17] (b 383 (w 431 [] (b 431 l (w 647 [3,5,7] l))) (w 431 []
          l))) (w 383 [3,7,17] (b 383 (w 431 [] (b 431 l (w 563 [5,7] l))) (w 431 [] l))))))))))))
        exact run t [11,43,47] [127,107,71,5,7,13,17,19,103,617,398581,23,31,53] 13 (by decide +kernel)
          hX (by decide) (keepAbsent h127 (keepAbsent h107 (keepAbsent h71 hY))) hN

-- e13_no71 uses 42 small interval-search certificates.
set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem e13_no71 {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*32768*∏ p ∈ P, (p+1) = 2^(m+1)*19683*∏ p ∈ P, p)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬c*c ∣ p+1)
    (hled : ¬3^(9+1) ∣ ∏ p ∈ P, (p+1)) (hm : 262 ≤ m)
    (hX : ∀ x ∈ ([11,43,47,53] : List ℕ), x ∈ P) (hY : ∀ y ∈ ([5,7,13,17,19,103,617,398581,23,31,71] : List ℕ), y ∉ P)
    (hN : ∀ p ∈ P, p < 13 → p ∈ ([11,43,47,53] : List ℕ)) : False := by
  let l : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) := .nil
  let u := BinaryTree.node (.inr none) l l
  let w (n : ℕ) (f : List ℕ) (left : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inl (n,f)) left l
  let b (p : ℕ) (left right : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ))) :=
    BinaryTree.node (.inr (some p)) left right
  have run := certificate (lim := 9) (by decide) (by decide) hP E s1 s3 s6 hled hm
  have keepPresent {X : List ℕ} {y : ℕ} (h : y ∈ P) (xs : ∀ x ∈ X, x ∈ P) : ∀ x ∈ y::X, x ∈ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (xs x)
  have keepAbsent {Y : List ℕ} {y : ℕ} (h : y ∉ P) (ys : ∀ x ∈ Y, x ∉ P) : ∀ x ∈ y::Y, x ∉ P := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ h) (ys x)
  have more {X : List ℕ} {y : ℕ} (lo : ∀ p ∈ P, p < 13 → p ∈ X) : ∀ p ∈ P, p < 13 → p ∈ y::X :=
    fun p hp hlt => List.mem_cons_of_mem _ (lo p hp hlt)
  by_cases h107 : 107 ∈ P
  ·
    by_cases h127 : 127 ∈ P
    ·
      by_cases h191 : 191 ∈ P
      ·
        let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
          (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,11] (w 211 [] (b 211 (w 421 [3,7,11] (b 421 (w 751 [3,7] (b 751 (w 1501
          [3,5,7,29] (w 3001 [3,19,23,29] (w 5503 [3,5,7,17] (b 5503 (w 6007 [] l) (w 6007 [] l))))) (w 1501 [3,5,7,29] (w
          3001 [3,23,29] (w 5503 [3,5,7,17,31] l))))) (w 751 [3,7] (b 751 (w 1501 [3,5,7] (w 3001 [3,7,19,23,29] (w 5503
          [3,5,17] l))) (w 1501 [3,5,7] (w 3001 [3,7,23,29] l)))))) (w 421 [3,7,11] (w 751 [3,7] (b 751 (w 1501 [3,5,7] (w
          3001 [3,19,23,29] l)) (w 1501 [3,5,7] l))))))))))
        exact run t [191,127,107,11,43,47,53] [5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
          (keepPresent h191 (keepPresent h127 (keepPresent h107 hX))) (by decide) hY (more (y := 191) (more (y := 127) (more (y := 107) hN)))
      ·
        by_cases h211 : 211 ∈ P
        ·
          by_cases h257 : 257 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [] (w 97 [3] (w 193 [11] (w 385 [3,11] (w 421 [] (b 421 (w 751 [3,7] (b 751 (w 1501 [3,5,13,29]
              (w 3001 [3,19,23,29] (w 4111 [3,7,17] l))) (w 1501 [3,5,13,29] (w 3001 [3,23,29] l)))) (w 751 [3,7] (b 751 (w
              1501 [3,5,13] (w 3001 [3,7,19,23,29] l)) (w 1501 [3,5,13] (w 3001 [3,7,23,29] l)))))))))))
            exact run t [257,211,127,107,11,43,47,53] [191,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
              (keepPresent h257 (keepPresent h211 (keepPresent h127 (keepPresent h107 hX)))) (by decide) (keepAbsent h191 hY) (more (y := 257) (more (y := 211) (more (y := 127) (more (y := 107) hN))))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3] (w 385 [3,7,11] (w 421 [] (b 421 (w 841 [3,7] (w 1123 [3,5,29] (b 1123
                (w 2245 [3,5,23,29] (w 4489 [3,5,7,17] l)) (w 2245 [3,5,23,29] (w 4489 [3,7,17] l))))) (w 841 [3,7] (w 1123
                [3,5] (b 1123 (w 2245 [3,5,7,23,29] l) (w 2245 [3,5,7,23,29] l)))))))))))
              exact run t [281,211,127,107,11,43,47,53] [257,191,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h211 (keepPresent h127 (keepPresent h107 hX)))) (by decide) (keepAbsent h257 (keepAbsent h191 hY)) (more (y := 281) (more (y := 211) (more (y := 127) (more (y := 107) hN))))
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,11] (w 383 [3,7,11] (b 383 (w 421 [] (b 421 (w 751 [3,7] (b 751 (w 1501
                [3,5,29] (w 1531 [19] (b 1531 (w 3061 [3,23,29] (b 3061 (w 5503 [3,7,17] l) (w 5503 [3,7,17] l))) (w 3061
                [3,23,29] l)))) (w 1501 [3,5,29] (w 1531 [3] (b 1531 (w 3061 [3,23,29,31] l) (w 3061 [3,23,29,31] l)))))) (w 751
                [3,7] (b 751 (w 1501 [3,5] (w 1531 [19] (b 1531 (w 3061 [3,7,23,29] l) (w 3061 [3,7,23,29] l)))) (w 1501 [3,5]
                (w 1531 [3] (b 1531 (w 3061 [3,7,23,29,31] l) (w 3061 [3,7,23,29,31] l)))))))) (w 421 [] (b 421 (w 563 [3,5,7]
                (b 563 (w 1125 [3,5,29] (w 2249 [3,5,23,29] l)) (w 641 [] (b 641 (w 751 [3] (b 751 (w 1501 [3,5,29] (w 3001
                [3,11,19,23] l)) (w 1501 [3,5,29] (w 3001 [3,11,23] l)))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19,29]
                (w 3041 [3,23,29] l)) (w 1031 [3,5,13,29] (b 1031 (w 2061 [3,19,23,29] l) (w 1283 [] (b 1283 (w 2565 [3,5,19,23]
                l) (w 1523 [5,19] (b 1523 (w 3045 [3,23,29] l) (w 2063 [3,5,23,29] l))))))))) (w 761 [] (b 761 (w 1521 [3,5,29]
                (w 3041 [3,23,29,31] l)) (w 1031 [3,5,13,29] (b 1031 (w 2061 [3,23,29] l) (w 1283 [7] (b 1283 (w 2565 [3,5,23]
                l) (w 1523 [3,5] (b 1523 (w 3045 [3,23,29,31] l) (w 2063 [3,5,23,29] l))))))))))))))) (w 563 [3,5,7] (b 563 (w
                1125 [3,5] (w 2249 [3,5,7,23,29] l)) (w 641 [] (b 641 (w 751 [3] (b 751 (w 1501 [3,5] (w 3001 [3,7,11,19,23] l))
                (w 1501 [3,5] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19] (w 3041 [3,7,23,29] l)) (w 1031 [3,5,13]
                (b 1031 (w 2061 [3,7,19,23,29] l) (w 1283 [5] (b 1283 (w 2565 [3,5,7,19,23] l) (w 1523 [5,19] (b 1523 l (w 2063
                [3,5,7,23,29] l))))))))) (w 761 [] (b 761 (w 1521 [3,5] l) (w 1031 [3,5,13] (b 1031 (w 2061 [3,7,23,29] l) (w
                1283 [5,7] (b 1283 l (w 1523 [3,5] l)))))))))))))))))))))
              exact run t [211,127,107,11,43,47,53] [281,257,191,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                (keepPresent h211 (keepPresent h127 (keepPresent h107 hX))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 hY))) (more (y := 211) (more (y := 127) (more (y := 107) hN)))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3,11] (w 257 [3,11] (b 257 (w 513 [3,7] (w 751 [3] (b 751 (w 1501
            [3,5,7,13] l) (w 1501 [3,5,7,13] l)))) (w 281 [] (b 281 (w 561 [3,7] (w 1121 [3,5,7] l)) (w 317 [] (b 317 (w 633
            [3,7] (w 751 [3] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l)))) (w 383 [3,7] (b 383 (w 751 [3,7] (b 751 (w 1501
            [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 1125 [3,5,7] l) (w 641 [5] (b 641 (w 751 [3] (b 751 (w
            1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19] l) (w 1031 [3,5,7,13]
            (b 1031 l (w 1283 [31] l))))) (w 761 [] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] l)))))))))))))))))))))
          exact run t [127,107,11,43,47,53] [211,191,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
            (keepPresent h127 (keepPresent h107 hX)) (by decide) (keepAbsent h211 (keepAbsent h191 hY)) (more (y := 127) (more (y := 107) hN))
    ·
      let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
        (w 25 [3] (w 49 [] (w 97 [3,5] (w 191 [3,11] (b 191 (w 211 [] (b 211 (w 421 [3,7] (b 421 (w 751 [3,7] (b 751 (w
        1501 [3,5,7,29] l) (w 1501 [3,5,7,29] l))) (w 751 [3,7] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))))) (w 421
        [3,7] (w 751 [3,7] l)))) (w 211 [] (b 211 (w 257 [3] (b 257 (w 421 [3] (b 421 (w 751 [3,7] (b 751 (w 1501
        [3,13,29] l) (w 1501 [3,13,29] l))) (w 751 [3,7] (b 751 (w 1501 [3,13] l) (w 1501 [3,13] l))))) (w 281 [] (b 281
        (w 421 [7] (b 421 (w 841 [3,7] (w 1123 [3,29] l)) (w 841 [3,7] l))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 751
        [3,7] (b 751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w 751 [3,7] (b 751 (w 1501 [3,5] l) (w 1501 [3,5] l)))))
        (w 421 [] (b 421 (w 563 [5,7] (b 563 (w 1125 [3,29] l) (w 641 [] (b 641 (w 751 [3] (b 751 (w 1501 [3,5,29] l) (w
        1501 [3,5,29] l))) (w 751 [3] (b 751 (w 1031 [3,13,29] l) (w 1031 [3,13,29] l))))))) (w 563 [5,7] (b 563 (w 1125
        [3] l) (w 641 [] (b 641 (w 751 [3] l) (w 751 [3] l))))))))))))) (w 257 [3] (b 257 (w 513 [3,7] (w 751 [3] l)) (w
        281 [] (b 281 (w 561 [3,7] (w 1121 [3,7] l)) (w 317 [] (b 317 (w 633 [3,7] l) (w 383 [3,7] (b 383 (w 751 [3,7]
        l) (w 563 [3,5,7] (b 563 l (w 641 [5] l))))))))))))))))))
      exact run t [107,11,43,47,53] [127,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
        (keepPresent h107 hX) (by decide) (keepAbsent h127 hY) (more (y := 107) hN)
  ·
    by_cases h127 : 127 ∈ P
    ·
      by_cases h191 : 191 ∈ P
      ·
        by_cases h211 : 211 ∈ P
        ·
          by_cases h257 : 257 ∈ P
          ·
            by_cases h281 : 281 ∈ P
            ·
              by_cases h383 : 383 ∈ P
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3] (w 193 [] (w 385 [3,11] (w 769 [3,7] (w 1123 [3,5,13,29] (b 1123 (w 1531 [3] (b
                    1531 (w 3061 [3,5,23] (b 3061 (w 4111 [3,7,17] (b 4111 (w 6121 [3] (b 6121 (w 8191 [3] (b 8191 (w 8221 [] (b
                    8221 (w 12241 [13,17] (b 12241 (w 16381 [5,19] (b 16381 (w 24481 [3,41] l) (w 24481 [3,41] l))) (w 16381 [5,19]
                    (b 16381 (w 32761 [3,41] l) (w 32761 [3,41] l))))) (w 12241 [13,17] (b 12241 (w 16381 [5,19] (b 16381 (w 24481
                    [3] l) (w 24481 [3] l))) (w 16381 [5,19] (b 16381 (w 32761 [3] l) (w 32761 [3] l))))))) (w 8221 [] (b 8221 (w
                    12241 [13,17] (b 12241 (w 24481 [3,5,19,41] l) (w 24481 [3,5,19,41] l))) (w 12241 [13,17] (b 12241 (w 24481
                    [3,5,19] l) (w 24481 [3,5,19] l))))))) (w 8191 [3] (b 8191 (w 8221 [] (b 8221 (w 16381 [3,5,13,17,19] l) (w
                    16381 [3,5,13,17,19] l))) (w 8221 [] (b 8221 (w 16441 [3,5,13,17,19] l) (w 16441 [3,5,13,17,19] l))))))) (w 6121
                    [3] (b 6121 (w 8191 [3] (b 8191 (w 12241 [3,13,17] (b 12241 (w 16381 [5,19] l) (w 16381 [5,19] l))) (w 12241
                    [3,13,17] l))) (w 8191 [3] (b 8191 (w 16381 [3,5,13,17,19] l) (w 16381 [3,5,13,17,19] l))))))) (w 4111 [3,7,17]
                    (b 4111 (w 8191 [3] (b 8191 (w 8221 [] (b 8221 (w 16381 [5,13,17,19,37] l) (w 16381 [5,13,17,19,37] l))) (w 8221
                    [] (b 8221 (w 16441 [3,5,13,17,19,37] l) (w 16441 [3,5,13,17,19,37] l))))) (w 8191 [3] (b 8191 (w 16381
                    [3,5,13,17,19,37] l) (w 16381 [3,5,13,17,19,37] l))))))) (w 3061 [3,5,23] (w 4111 [3,7,17] (b 4111 (w 8191
                    [3,11] l) (w 8191 [3,11] l)))))) (w 1531 [3] (b 1531 (w 3061 [3,5,23] (b 3061 (w 4111 [3,7,17] (b 4111 (w 6121
                    [3,5] (b 6121 (w 8191 [3] l) (w 8191 [3] l))) (w 6121 [3,5] (b 6121 (w 8191 [3] l) (w 8191 [3] l))))) (w 4111
                    [3,7,17] (b 4111 (w 8191 [3,5] l) (w 8191 [3,5] l))))) (w 3061 [3,5,23] (w 4111 [3,7,17] (b 4111 (w 8191
                    [3,5,11] l) (w 8191 [3,5,11] l))))))))))))))
                  exact run t [421,383,281,257,211,191,127,11,43,47,53] [107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h383 (keepPresent h281 (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))))))) (by decide) (keepAbsent h107 hY) (more (y := 421) (more (y := 383) (more (y := 281) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN)))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3] (w 193 [] (w 385 [3,11] (w 769 [3,7] (w 1123 [3,5,13] (b 1123 (w 1531 [3] (b 1531
                    (w 3061 [3,5,7,23] (b 3061 (w 4111 [3,17] l) (w 4111 [3,17] l))) (w 3061 [3,5,7,23] (w 4111 [3,17] l)))) (w 1531
                    [3] (b 1531 (w 3061 [3,5,7,23] (b 3061 (w 4111 [3,17] l) (w 4111 [3,17] l))) (w 3061 [3,5,7,23] l)))))))))))
                  exact run t [383,281,257,211,191,127,11,43,47,53] [421,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h281 (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))))) (by decide) (keepAbsent h421 (keepAbsent h107 hY)) (more (y := 383) (more (y := 281) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN))))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [] (w 385 [3,11] (w 421 [] (b 421 (w 761 [3,7] (b 761 (w 1123 [3,7,13,29]
                  (b 1123 (w 2245 [3,23] (w 4111 [3,5,7,17] l)) (w 2245 [3,23] (w 4111 [3,5,7,17] l)))) (w 1123 [3,5,7,13,29] (b
                  1123 (w 1523 [5] (b 1523 (w 3045 [3,5,23] (w 4111 [3,5,7] l)) (w 3045 [3,5,23,29] (w 3083 [5,11,37] l)))) (w
                  1523 [5] (b 1523 (w 3045 [3,23] l) (w 3045 [3,5,23,29] l))))))) (w 761 [3,7] (b 761 (w 1123 [3,7,13] (b 1123 (w
                  2245 [3,7,23] l) (w 2245 [3,7,23] l))) (w 1123 [3,5,7,13] (b 1123 (w 1523 [5] (b 1523 (w 3045 [3,5,7,23] l) (w
                  2531 [3,5,7,23,29] l))) (w 1523 [5] (b 1523 (w 3045 [3,7,23] l) (w 2531 [3,5,7,23,29] l))))))))))))))
                exact run t [281,257,211,191,127,11,43,47,53] [383,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h281 (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))))) (by decide) (keepAbsent h383 (keepAbsent h107 hY)) (more (y := 281) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN)))))
            ·
              by_cases h383 : 383 ∈ P
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [11] (w 385 [3,11] (w 563 [3,7] (b 563 (w 1125 [3,5,7,13,29] (w 1531 [3]
                    (b 1531 (w 2251 [3,23] (b 2251 (w 3061 [5] (b 3061 (w 4111 [3,7,17] (b 4111 (w 6121 [3,7] l) (w 6121 [3,7] l)))
                    (w 4111 [3,7,17] l))) (w 3061 [5] (b 3061 (w 4111 [3,7,17] l) (w 4111 [3,7,17] l))))) (w 2251 [3,23] (b 2251 (w
                    4111 [3,5,7,17] l) (w 4111 [3,5,7,17] l)))))) (w 751 [] (b 751 (w 761 [] (b 761 (w 1521 [3,7,13,19,29] (w 1531
                    [3] (b 1531 (w 3061 [3,5,17,23] (b 3061 (w 4111 [3,7] (b 4111 (w 6007 [] l) (w 6007 [] l))) (w 4111 [3,7] (b
                    4111 (w 6007 [] l) (w 6007 [] l))))) (w 3061 [3,5,17,23] (w 4111 [3,7] l))))) (w 1521 [3,5,7,13,19,29] (w 1523
                    [] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23] (b 3061 (w 4111 [3,7] l) (w 4111 [3,7] l))) (w 3061 [3,5,23] (w
                    4111 [3,7] l)))) (w 1531 [3] (b 1531 (w 3061 [3,5,11,23,29] (b 3061 (w 3083 [37] (b 3083 (w 6007 [3,7,17] l) (w
                    4111 [3,7,17] l))) (w 3083 [37] (b 3083 (w 6007 [3,7,17] l) (w 4111 [3,7,17] l))))) (w 2297 [3,5,23,29] (b 2297
                    (w 4111 [3,5,7,17] l) (w 3083 [3,5,11,37] (b 3083 l (w 4111 [3,7,17] l)))))))))))) (w 761 [] (b 761 (w 1521
                    [3,7,13,29] (w 1531 [3] (b 1531 (w 3061 [3,5,17,23,31] (b 3061 (w 4111 [3,7] l) (w 4111 [3,7] l))) (w 3061
                    [3,5,17,23,31] l)))) (w 1521 [3,5,7,13,29] (w 1523 [] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23,31] l) (w 3061
                    [3,5,23,31] l))) (w 1531 [3] (b 1531 (w 3061 [3,5,11,23,29,31] l) (w 2297 [3,5,23,29] (b 2297 (w 4111
                    [3,5,7,17,31] l) (w 3083 [3,5,11,31,37] l)))))))))))))))))))
                  exact run t [421,383,257,211,191,127,11,43,47,53] [281,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h383 (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))))) (by decide) (keepAbsent h281 (keepAbsent h107 hY)) (more (y := 421) (more (y := 383) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [11] (w 385 [3,11] (w 563 [3,7] (b 563 (w 1125 [3,5,7,13] (w 1531 [3] (b
                    1531 (w 2251 [3,7,23] (b 2251 (w 3061 [5] l) (w 3061 [5] l))) (w 2251 [3,7,23] l)))) (w 751 [] (b 751 (w 761 []
                    (b 761 (w 1521 [3,7,13,19] (w 1531 [3] (b 1531 (w 3061 [3,5,7,17,23] l) (w 3061 [3,5,7,17,23] l)))) (w 1521
                    [3,5,7,13,19] (w 1523 [] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,7,23] l) (w 3061 [3,5,7,23] l))) (w 1531 [3]
                    (b 1531 (w 2531 [3,5,7,23,29] l) (w 2297 [3,5,7,23,29] l)))))))) (w 761 [] (b 761 (w 1521 [3,7,13] (w 1531 [3]
                    (b 1531 (w 3061 [3,5,7,17,23,31] l) (w 3061 [3,5,7,17,23,31] l)))) (w 1521 [3,5,7,13] (w 1523 [] (b 1523 (w 1531
                    [3] (b 1531 (w 3061 [3,5,7,23,31] l) (w 3061 [3,5,7,23,31] l))) (w 1531 [3] (b 1531 (w 2531 [3,5,7,23,29] l) (w
                    2297 [3,5,7,23,29] l)))))))))))))))))
                  exact run t [383,257,211,191,127,11,43,47,53] [421,281,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))))) (by decide) (keepAbsent h421 (keepAbsent h281 (keepAbsent h107 hY))) (more (y := 383) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [11] (w 385 [3,7,11] (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 761 [] (b
                  761 (w 1521 [3,7,13,29] (w 2251 [3,23] l)) (w 1521 [3,5,7,13,29] (w 1523 [] (b 1523 (w 2251 [3,23] l) (w 2251
                  [3,5,23] l)))))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,13,19,29] (w 3041 [3,5,23,29] l)) (w 1151
                  [3,5,7,13,29] (b 1151 (w 2301 [3,19,23] l) (w 1523 [19] (b 1523 (w 3045 [3,5,23,29] l) (w 3045 [3,5,7,23,29]
                  l))))))) (w 761 [] (b 761 (w 1521 [3,5,7,13,29] (w 3041 [3,5,23,29,31] l)) (w 1151 [3,5,7,13,29] (b 1151 (w 2301
                  [3,23] l) (w 1523 [3] (b 1523 (w 3045 [3,5,23,29,31] l) (w 3045 [3,5,7,19,23,29,31] l))))))))))) (w 563 [3,7] (b
                  563 (w 761 [] (b 761 (w 1521 [3,7,13] (w 2251 [3,7,23] l)) (w 1521 [3,5,7,13] (w 1523 [] (b 1523 l (w 2251
                  [3,5,7,23] l)))))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,13,19] (w 2531 [3,5,7,23,29] l)) (w 1151
                  [3,5,7,13] (b 1151 (w 2301 [3,7,19,23] l) (w 1523 [5,19] (b 1523 (w 2531 [3,5,7,23,29] l) (w 2531 [3,5,7,23,29]
                  l))))))) (w 761 [] (b 761 (w 1521 [3,5,7,13] l) (w 1151 [3,5,7,13] (b 1151 (w 2301 [3,7,23] l) (w 1523 [3,5]
                  l))))))))))))))))
                exact run t [257,211,191,127,11,43,47,53] [383,281,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h257 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h107 hY))) (more (y := 257) (more (y := 211) (more (y := 191) (more (y := 127) hN))))
          ·
            by_cases h281 : 281 ∈ P
            ·
              by_cases h383 : 383 ∈ P
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3] (w 385 [3,7,11] (w 761 [3,5,7] (b 761 (w 1123 [3,7,29] (b 1123 (w 1531
                    [3,5] (b 1531 (w 3061 [3,5,17,23] (b 3061 (w 5503 [3,7] l) (w 5503 [3,7] l))) (w 3061 [3,5,17,23] (w 5503 [3,7]
                    l)))) (w 1531 [3,5] (b 1531 (w 3061 [3,5,17,23] l) (w 3061 [3,5,17,23] l))))) (w 1031 [3,5,7,13,29] (b 1031 (w
                    1123 [] (b 1123 (w 1531 [3] (b 1531 (w 3061 [3,5,23] (b 3061 (w 6121 [3,7,17] l) (w 6121 [3,7,17] l))) (w 3061
                    [3,5,23] l))) (w 1531 [3] (b 1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))))) (w 1123 [] (b 1123 (w 1523 [5] (b
                    1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23] (b 3061 (w 5503 [3,7] l) (w 5503 [3,7] l))) (w 3061 [3,5,23] l))) (w
                    1531 [3] (b 1531 (w 2063 [3,5,23] (b 2063 (w 3061 [5] l) (w 3061 [3,5,11,29] (b 3061 (w 4127 [3,7,17,37] l) (w
                    4127 [3,7,17,37] l))))) (w 2063 [3,5,23] (b 2063 (w 4125 [3,5,7,17] l) (w 2297 [5,29] (b 2297 (w 4593 [3,5,7,17]
                    l) (w 4127 [3,5,7,11,17,37] l))))))))) (w 1523 [5] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23] l) (w 3061
                    [3,5,23] l))) (w 1531 [3] (b 1531 (w 2063 [3,5,23] (b 2063 (w 3061 [3,5] l) (w 3061 [3,5,11,29] l))) (w 2063
                    [3,5,23] (b 2063 (w 4125 [3,5,7,17] l) (w 2297 [3,29] (b 2297 (w 4593 [3,5,7,17] l) (w 3371 [3,5,7,11,37]
                    l))))))))))))))))))))
                  exact run t [421,383,281,211,191,127,11,43,47,53] [257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h383 (keepPresent h281 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))))) (by decide) (keepAbsent h257 (keepAbsent h107 hY)) (more (y := 421) (more (y := 383) (more (y := 281) (more (y := 211) (more (y := 191) (more (y := 127) hN))))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3] (w 385 [3,7,11] (w 761 [3,5,7] (b 761 (w 1123 [3,7] (b 1123 (w 1531
                    [3,5] (b 1531 (w 3061 [3,5,7,17,23] l) (w 3061 [3,5,7,17,23] l))) (w 1531 [3,5] (b 1531 (w 3061 [3,5,7,17,23] l)
                    (w 3061 [3,5,7,17,23] l))))) (w 1031 [3,5,7,13] (b 1031 (w 1123 [] (b 1123 (w 1531 [3] (b 1531 (w 3061
                    [3,5,7,23] l) (w 3061 [3,5,7,23] l))) (w 1531 [3] (b 1531 (w 3061 [3,5,7,23] l) (w 3061 [3,5,7,23] l))))) (w
                    1123 [] (b 1123 (w 1523 [5] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,7,23] l) (w 3061 [3,5,7,23] l))) (w 1531
                    [3] (b 1531 (w 2063 [3,5,7,23] (b 2063 (w 3061 [5] l) (w 2531 [5,29] l))) (w 2063 [3,5,7,23] l))))) (w 1523 [5]
                    (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,7,23] l) (w 3061 [3,5,7,23] l))) (w 1531 [3] (b 1531 (w 2063 [3,5,7,23]
                    l) (w 2063 [3,5,7,23] l))))))))))))))))
                  exact run t [383,281,211,191,127,11,43,47,53] [421,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h281 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))))) (by decide) (keepAbsent h421 (keepAbsent h257 (keepAbsent h107 hY))) (more (y := 383) (more (y := 281) (more (y := 211) (more (y := 191) (more (y := 127) hN)))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,7,11] (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1031
                  [3,7,13,29] (b 1031 (w 1123 [] (b 1123 (w 2245 [3,23] l) (w 2245 [3,23] l))) (w 1123 [] (b 1123 (w 2063 [3,5,23]
                  l) (w 2063 [3,5,23] l))))) (w 773 [7,13] (b 773 (w 1123 [3,5,29] (b 1123 (w 2245 [3,23] l) (w 2245 [3,23] l)))
                  (w 1031 [3,5,29] (b 1031 (w 1123 [] (b 1123 (w 1523 [5] (b 1523 (w 3045 [3,5,23] l) (w 3045 [3,5,23,29] l))) (w
                  1523 [5] (b 1523 (w 3045 [3,23] l) (w 3045 [3,5,23,29] l))))) (w 1123 [] (b 1123 (w 1151 [5] (b 1151 (w 2301
                  [3,5,23] l) (w 1523 [5] (b 1523 (w 2063 [3,5,23] l) (w 2063 [3,5,7,23] l))))) (w 1151 [5] (b 1151 (w 2301
                  [3,5,23] l) (w 1523 [5] (b 1523 (w 2063 [3,5,23] l) (w 2063 [3,5,7,23] l))))))))))))) (w 761 [3,5,7] (b 761 (w
                  1031 [3,7,13] (b 1031 (w 1123 [] (b 1123 (w 2245 [3,7,23] l) (w 2245 [3,7,23] l))) (w 1123 [] (b 1123 (w 2063
                  [3,5,7,23] l) (w 2063 [3,5,7,23] l))))) (w 773 [7,13] (b 773 (w 1123 [3,5] (b 1123 (w 2245 [3,7,23] l) (w 2245
                  [3,7,23] l))) (w 1031 [3,5] (b 1031 (w 1123 [] (b 1123 (w 1523 [5] (b 1523 l (w 2531 [3,5,7,23,29] l))) (w 1523
                  [5] l))) (w 1123 [] (b 1123 (w 1151 [5] (b 1151 (w 2301 [3,5,7,23] l) (w 1523 [5] (b 1523 l (w 2063 [3,5,7,23]
                  l))))) (w 1151 [5] (b 1151 (w 2301 [3,5,7,23] l) (w 1523 [5] l))))))))))))))))))
                exact run t [281,211,191,127,11,43,47,53] [383,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h281 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))) (by decide) (keepAbsent h383 (keepAbsent h257 (keepAbsent h107 hY))) (more (y := 281) (more (y := 211) (more (y := 191) (more (y := 127) hN))))
            ·
              by_cases h383 : 383 ∈ P
              ·
                by_cases h421 : 421 ∈ P
                ·
                  by_cases h563 : 563 ∈ P
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [] (w 97 [3,5] (w 193 [3] (w 385 [3,7,11] (w 761 [3,5,7] (b 761 (w 1521 [3,5,7,29] (w 1531 [3]
                      (b 1531 (w 2251 [3,23] l) (w 2251 [3,23] l)))) (w 1031 [3,5,7,13,29] (b 1031 (w 1531 [3] (b 1531 (w 2251 [3,23]
                      l) (w 2251 [3,23] l))) (w 1523 [3,5] (b 1523 (w 1531 [3] (b 1531 (w 2251 [3,23] l) (w 2251 [3,23] l))) (w 1531
                      [3] (b 1531 (w 2063 [3,5,23] (b 2063 l (w 2251 [] l))) (w 2063 [3,5,23] l))))))))))))))
                    exact run t [563,421,383,211,191,127,11,43,47,53] [281,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                      (keepPresent h563 (keepPresent h421 (keepPresent h383 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY))) (more (y := 563) (more (y := 421) (more (y := 383) (more (y := 211) (more (y := 191) (more (y := 127) hN))))))
                  ·
                    let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                      (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,7,11] (w 751 [3,5,7] (b 751 (w 761 [] (b 761 (w 1031
                      [3,7,13,29] (b 1031 (w 1531 [3,19] (b 1531 (w 3061 [3,5,17,23] l) (w 3061 [3,5,17,23] l))) (w 1531 [3,5,19] (b
                      1531 (w 2063 [3,5,23] (b 2063 (w 3061 [3,5,17] l) (w 3061 [3,5,17,29] l))) (w 2063 [3,5,23] (b 2063 l (w 2297
                      [29] l))))))) (w 773 [3,7,13] (b 773 (w 1531 [3,5,19,29] (b 1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w
                      1031 [3,5,29] (b 1031 (w 1523 [5,19] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w
                      1531 [3] (b 1531 (w 3061 [3,5,11,23,29] l) (w 2297 [3,5,23,29] l))))) (w 1151 [5] (b 1151 (w 1531 [3,5,19] (b
                      1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w 1523 [5,19] (b 1523 (w 1531 [3] (b 1531 (w 2063 [3,5,23] (b
                      2063 l (w 3061 [3,5,29] l))) (w 2063 [3,5,23] l))) (w 1531 [3] (b 1531 (w 2063 [3,5,7,23] (b 2063 (w 3061
                      [3,5,11,29] l) (w 3061 [3,5,7,11,29] l))) (w 2063 [3,5,7,23] (b 2063 l (w 2297 [5,29] l))))))))))))))) (w 761 []
                      (b 761 (w 1031 [3,7,13,29] (b 1031 (w 1531 [3] (b 1531 (w 3061 [3,5,17,23,31] l) (w 3061 [3,5,17,23,31] l))) (w
                      1531 [3,5,7] (b 1531 (w 2063 [3,5,23] l) (w 2063 [3,5,23] l))))) (w 773 [3,7,13] (b 773 (w 1531 [3,5,29] (b 1531
                      (w 3061 [3,5,23,31] l) (w 3061 [3,5,23,31] l))) (w 1031 [3,5,29] (b 1031 (w 1523 [3,5,7] (b 1523 (w 1531 [3] (b
                      1531 (w 3061 [3,5,23,31] l) (w 3061 [3,5,23,31] l))) (w 1531 [3] (b 1531 (w 3061 [3,5,11,23,29,31] l) (w 2297
                      [3,5,23,29] l))))) (w 1151 [5,7] (b 1151 (w 1531 [3,5] (b 1531 (w 3061 [3,5,23,31] l) (w 3061 [3,5,23,31] l)))
                      (w 1523 [3,5] (b 1523 (w 1531 [3] (b 1531 (w 2063 [3,5,23] l) (w 2063 [3,5,23] l))) (w 1531 [3] (b 1531 (w 2063
                      [3,5,7,19,23] l) (w 2063 [3,5,7,19,23] l))))))))))))))))))))
                    exact run t [421,383,211,191,127,11,43,47,53] [563,281,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                      (keepPresent h421 (keepPresent h383 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))))) (by decide) (keepAbsent h563 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY)))) (more (y := 421) (more (y := 383) (more (y := 211) (more (y := 191) (more (y := 127) hN)))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,7,11] (w 563 [3,5,7] (b 563 (w 761 [3] (b 761 (w 1521
                    [3,5,7] (w 1531 [3] (b 1531 (w 2251 [7,23] l) (w 2251 [7,23] l)))) (w 1031 [3,5,7,13] (b 1031 (w 1531 [3] l) (w
                    1523 [3,5] (b 1523 l (w 1531 [3] (b 1531 (w 2063 [3,5,7,23] l) (w 2063 [3,5,7,23] l))))))))) (w 751 [3,5] (b 751
                    (w 761 [] (b 761 (w 1031 [3,7,13] (b 1031 (w 1531 [3,19] (b 1531 (w 3061 [3,5,7,17,23] l) (w 3061 [3,5,7,17,23]
                    l))) (w 1531 [3,5,19] (b 1531 (w 2063 [5,7,23] l) (w 2063 [5,7,23] l))))) (w 773 [3,7,13] (b 773 (w 1531
                    [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1523 [5,19] (b 1523 (w 1531 [3] (b 1531 (w 3061 [3,5,7,23] l) (w 3061
                    [3,5,7,23] l))) (w 1531 [3] (b 1531 (w 2531 [3,5,7,23,29] l) (w 2297 [3,5,7,23,29] l))))) (w 1151 [5] (b 1151 (w
                    1531 [3,5,19] (b 1531 (w 3061 [3,5,7,23] l) (w 3061 [3,5,7,23] l))) (w 1523 [5,19] (b 1523 (w 1531 [3] (b 1531
                    (w 2063 [5,7,23] l) (w 2063 [5,7,23] l))) (w 1531 [3] (b 1531 (w 2063 [3,5,7,23] l) (w 2063 [3,5,7,23]
                    l))))))))))))) (w 761 [] (b 761 (w 1031 [3,7,13] (b 1031 (w 1531 [3] l) (w 1531 [3,5,7] l))) (w 773 [3,7,13] (b
                    773 (w 1531 [3,5] l) (w 1031 [3,5] (b 1031 (w 1523 [3,5,7] l) (w 1151 [5,7] (b 1151 (w 1531 [3,5] l) (w 1523
                    [3,5] l))))))))))))))))))
                  exact run t [383,211,191,127,11,43,47,53] [421,281,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))) (by decide) (keepAbsent h421 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY)))) (more (y := 383) (more (y := 211) (more (y := 191) (more (y := 127) hN))))
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 431 [] (b 431 (w 751 [3,7] (b 751 (w 1501
                    [3,5,7,29] (w 1723 [3,19] l)) (w 1501 [3,5,7,29] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031
                    [3,7,13,29] (b 1031 (w 2061 [3,23] l) (w 2061 [3,5,23] l))) (w 773 [7,13] (b 773 (w 1545 [3,5,29] l) (w 1031
                    [3,5,29] (b 1031 (w 1523 [3,5] l) (w 1151 [3,5] (b 1151 (w 2251 [3,5,23] l) (w 1523 [5] (b 1523 l (w 2063
                    [3,5,7,23] l))))))))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [7,13] (b 773 (w 1545 [3,19,29] l) (w 1031
                    [3,29] (b 1031 (w 2061 [3,5,19,23] l) (w 1151 [5] (b 1151 (w 2301 [3,5,19,23] l) (w 2063 [3,5,7,19,23] l)))))))
                    (w 773 [7,13] (b 773 (w 1523 [3,5,19,29] l) (w 863 [29] (b 863 (w 1725 [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1151
                    [5] (b 1151 (w 2301 [3,19,23] l) (w 1523 [19] (b 1523 l (w 3045 [3,5,7,23,29] l))))) (w 1151 [5] (b 1151 (w 1523
                    [5,19] (b 1523 l (w 2063 [3,5,23] l))) (w 1523 [5,19] (b 1523 (w 2063 [3,5,7,23] l) (w 2063 [3,5,7,11,23]
                    l))))))))))))) (w 761 [] (b 761 (w 773 [7,13] (b 773 (w 1545 [3,29] l) (w 1031 [3,5,29] (b 1031 (w 2061
                    [3,5,7,23] l) (w 1151 [5,7] (b 1151 (w 2301 [3,5,23] l) (w 2063 [3,5,7,19,23] l))))))) (w 773 [7,13] (b 773 (w
                    1523 [3,5,7,29] l) (w 863 [5,29] (b 863 (w 1725 [3,5] l) (w 1031 [3,5] (b 1031 (w 1151 [5,7] (b 1151 (w 2301
                    [3,23] l) (w 1523 [3] l))) (w 1151 [5,7] (b 1151 (w 1523 [3,5] l) (w 1523 [3,5] l))))))))))))))))))))))
                  exact run t [421,211,191,127,11,43,47,53] [383,281,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h211 (keepPresent h191 (keepPresent h127 hX)))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY)))) (more (y := 421) (more (y := 211) (more (y := 191) (more (y := 127) hN))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 431 [] (b 431 (w 751 [3,7] (b 751 (w 1501
                    [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,7,13] (b 1031 (w 2061
                    [3,7,23] l) (w 2061 [3,5,7,23] l))) (w 773 [7,13] (b 773 (w 1545 [3,5] l) (w 1031 [3,5] (b 1031 (w 1523 [3,5] l)
                    (w 1151 [3,5] (b 1151 (w 2251 [3,5,7,23] l) (w 1523 [5] l))))))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773
                    [7,13] (b 773 (w 1545 [3,19] l) (w 1031 [3] (b 1031 (w 2061 [3,5,7,19,23] l) (w 1151 [5] (b 1151 (w 2301
                    [3,5,7,19,23] l) (w 2063 [3,5,7,19,23] l))))))) (w 773 [7,13] (b 773 (w 1523 [3,5,19] l) (w 863 [3] (b 863 (w
                    1725 [3,5,7,19] l) (w 1031 [3,5] (b 1031 (w 1151 [5] (b 1151 (w 2301 [3,7,19,23] l) (w 1523 [5,19] l))) (w 1151
                    [5] (b 1151 (w 1523 [5,19] l) (w 1523 [5,19] l))))))))))) (w 761 [] (b 761 (w 773 [7,13] (b 773 (w 1545 [3] l)
                    (w 1031 [3,5] (b 1031 (w 2061 [3,5,7,23] l) (w 1151 [5,7] (b 1151 (w 2301 [3,5,7,23] l) (w 2063 [3,5,7,19,23]
                    l))))))) (w 773 [7,13] (b 773 (w 1523 [3,5,7] l) (w 863 [3,5] (b 863 (w 1725 [3,5,7] l) (w 1031 [3,5] (b 1031 (w
                    1151 [5,7] (b 1151 l (w 1523 [3,5] l))) (w 1151 [5,7] (b 1151 (w 1523 [3,5] l) (w 1523 [3,5]
                    l))))))))))))))))))))))
                  exact run t [211,191,127,11,43,47,53] [421,383,281,257,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h211 (keepPresent h191 (keepPresent h127 hX))) (by decide) (keepAbsent h421 (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h107 hY))))) (more (y := 211) (more (y := 191) (more (y := 127) hN)))
        ·
          by_cases h257 : 257 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 281 [3,11] (b 281 (w 317 [] (b 317 (w 633 [3,7] (w 1123
              [3,5,7,13] (b 1123 (w 2245 [3,7,23] l) (w 2245 [3,7,23] l)))) (w 383 [3] (b 383 (w 765 [3,7] (w 1123 [3,5,7,13]
              (b 1123 (w 1531 [3] (b 1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w 1531 [3] l)))) (w 761 [3,5,7] (b 761 (w
              1123 [3,7,13] (b 1123 (w 2245 [3,23] l) (w 2245 [3,23] l))) (w 1123 [3,5,7,13] (b 1123 (w 1523 [5,31] l) (w 1523
              [5,31] l))))))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 751 [3,7] (b 751 (w 1501 [3,5,7,13] (w 1531 [3,19] (b
              1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l)))) (w 1501 [3,5,7,13] l))) (w 563 [3,7] (b 563 (w 1125 [3,5,7,13]
              (w 2249 [3,7,23] l)) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,7,13,19] l) (w 1521 [3,5,7,13,19] l))) (w 761
              [] (b 761 (w 1521 [3,7,13] l) (w 1521 [3,5,7,13] l))))))))) (w 383 [3] (b 383 (w 563 [3,7] (b 563 (w 1125
              [3,5,7,13] (w 1531 [3] l)) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,7,13,19] l) (w 1521 [3,5,7,13,19,31]
              l))) (w 761 [] (b 761 (w 1521 [3,7,13] l) (w 1521 [3,5,7,13,31] l))))))) (w 563 [3,7] (b 563 (w 761 [5] (b 761
              (w 1521 [3,7,13] l) (w 1521 [3,5,7,13,31] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,13,19,31] l) (w
              953 [7,13] (b 953 (w 1905 [3,5,13,19] l) (w 1151 [3,5,13] (b 1151 l (w 1523 [19,31] l))))))) (w 761 [] (b 761 (w
              1521 [3,5,7,13,31] l) (w 953 [5,7,13] (b 953 l (w 1151 [3,5,7,13] l)))))))))))))))))))
            exact run t [257,191,127,11,43,47,53] [211,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
              (keepPresent h257 (keepPresent h191 (keepPresent h127 hX))) (by decide) (keepAbsent h211 (keepAbsent h107 hY)) (more (y := 257) (more (y := 191) (more (y := 127) hN)))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 317 [3,7,11] (b 317 (w 383 [3,7] (b 383 (w 765 [3,7] (w 1123
                [3,5] (b 1123 (w 1531 [3,5,7] (b 1531 (w 3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w 1531 [3,5,7] l)))) (w 761
                [3,5,7] (b 761 (w 1123 [3,7] l) (w 1031 [3,5,7,13] (b 1031 (w 1123 [] l) (w 1123 [] (b 1123 (w 1523 [5,7] l) (w
                1523 [5,7] l))))))))) (w 383 [3,7] (b 383 (w 761 [3,5,7] (b 761 (w 1123 [3,7] (b 1123 (w 1531 [3,5] l) (w 1531
                [3,5] l))) (w 1031 [3,5,7,13] (b 1031 (w 1123 [] (b 1123 (w 1531 [3] l) (w 1531 [3] l))) (w 1123 [] (b 1123 (w
                1523 [5,31] l) (w 1523 [5,31] l))))))) (w 761 [3,5,7] (b 761 (w 1031 [3,7,13] l) (w 773 [7,13] (b 773 (w 1123
                [3,5,7] l) (w 953 [7] (b 953 l (w 1031 [3,5] (b 1031 l (w 1123 [] l)))))))))))))))))
              exact run t [281,191,127,11,43,47,53] [257,211,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h191 (keepPresent h127 hX))) (by decide) (keepAbsent h257 (keepAbsent h211 (keepAbsent h107 hY))) (more (y := 281) (more (y := 191) (more (y := 127) hN)))
            ·
              by_cases h317 : 317 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 383 [3,7,11] (b 383 (w 563 [3,5,7] (b 563 (w 1125 [3,5,7] (w
                  1531 [3,5,7] l)) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,7,19] l) (w 1031 [3,5,7,13] (b 1031 (w 1531
                  [3,7,19] l) (w 1523 [5,7,19] l))))) (w 761 [] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] (b 1031 (w 1531 [3,7]
                  l) (w 1523 [3,5,7] l))))))))) (w 563 [3,5,7] (b 563 (w 761 [3] (b 761 (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] l)))
                  (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 1031 [3,7,13] (b 1031 l (w 1901 [3,5,7,19] l))) (w 773 [7,13] (b 773 (w
                  1545 [3,5,7,19] l) (w 1031 [3,5] (b 1031 (w 1523 [5,7,19] l) (w 1151 [5] l))))))) (w 761 [] (b 761 (w 1031
                  [3,7,13] l) (w 773 [7,13] (b 773 (w 1545 [3,5,7] l) (w 1031 [3,5] l)))))))))))))))
                exact run t [317,191,127,11,43,47,53] [281,257,211,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h317 (keepPresent h191 (keepPresent h127 hX))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h211 (keepAbsent h107 hY)))) (more (y := 317) (more (y := 191) (more (y := 127) hN)))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 383 [3,5,7,11] (b 383 (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761
                  (w 1521 [3,5,7] l) (w 1031 [3,5,7,13] (b 1031 (w 1531 [3] l) (w 1523 [3,5,31] l))))) (w 751 [3,5] (b 751 (w 761
                  [] (b 761 (w 1031 [3,7,13] (b 1031 (w 1531 [3,19] l) (w 1531 [3,5,19,31] l))) (w 773 [3,7,13] (b 773 (w 1531
                  [3,5,7,19] l) (w 953 [7] (b 953 (w 1531 [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1523 [5,19,31] l) (w 1151 [5] (b
                  1151 l (w 1523 [5,19,31] l))))))))))) (w 761 [] (b 761 (w 1031 [3,7,13] (b 1031 l (w 1531 [3,5,7,31] l))) (w 773
                  [3,7,13] (b 773 (w 1531 [3,5,7] l) (w 953 [5,7] (b 953 l (w 1031 [3,5] (b 1031 (w 1523 [3,5,7,31] l) (w 1151
                  [5,7] l))))))))))))) (w 431 [3] (b 431 (w 751 [3,7] (b 751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563
                  [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,7,13] l) (w 773 [7,13] (b 773 (w 1545 [3,5,7] l) (w 953 [7] (b 953
                  l (w 1031 [3,5] l))))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [7,13] (b 773 (w 1545 [3,7,19] l) (w 953
                  [7] (b 953 l (w 1031 [3] l))))) (w 773 [7,13] (b 773 (w 1523 [3,5,7,19,31] l) (w 863 [7] (b 863 (w 1725 [3,5,19]
                  l) (w 953 [] (b 953 l (w 1031 [3,5] (b 1031 l (w 1151 [5] l))))))))))) (w 761 [] (b 761 (w 773 [7,13] (b 773 (w
                  1545 [3,7] l) (w 953 [5,7] l))) (w 773 [7,13] (b 773 (w 1523 [3,5,7,31] l) (w 863 [5,7] (b 863 l (w 953 [] (b
                  953 l (w 1031 [3,5] l)))))))))))))))))))))
                exact run t [191,127,11,43,47,53] [317,281,257,211,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h191 (keepPresent h127 hX)) (by decide) (keepAbsent h317 (keepAbsent h281 (keepAbsent h257 (keepAbsent h211 (keepAbsent h107 hY))))) (more (y := 191) (more (y := 127) hN))
      ·
        by_cases h211 : 211 ∈ P
        ·
          by_cases h257 : 257 ∈ P
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [11] (w 383 [3,7,11] (b 383 (w 421 [] (b 421 (w 761 [3,7] (b 761 (w 1123
                [3,13,29] (b 1123 (w 1531 [3] (b 1531 (w 3061 [3,5,17,23] l) (w 3061 [3,5,17,23] l))) (w 1531 [3] (b 1531 (w
                3061 [3,17,23] l) (w 3061 [3,17,23] l))))) (w 1123 [3,5,13,29] (b 1123 (w 1523 [] (b 1523 (w 1531 [] (b 1531 (w
                3061 [3,5,23] l) (w 3061 [3,5,23] l))) (w 1531 [] (b 1531 (w 3061 [3,5,11,23] l) (w 2297 [3,5,23] l))))) (w 1523
                [] (b 1523 (w 1531 [] (b 1531 (w 3061 [3,23] l) (w 3061 [3,23] l))) (w 1531 [] (b 1531 (w 3061 [3,5,11,23] l) (w
                2297 [3,5,23] l))))))))) (w 761 [3,7] (b 761 (w 1123 [3,13] (b 1123 (w 1531 [3] (b 1531 (w 3061 [3,5,7,17,23] l)
                (w 3061 [3,5,7,17,23] l))) (w 1531 [3] l))) (w 1123 [3,5,13] (b 1123 (w 1523 [5] (b 1523 l (w 1531 [] (b 1531 (w
                2531 [3,5,7,23] l) (w 2297 [3,5,7,23] l))))) (w 1523 [5] l))))))) (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1123
                [3,13,29] (b 1123 (w 2245 [3,5,23] l) (w 2245 [3,5,23] l))) (w 1123 [3,5,13,29] (b 1123 (w 1151 [] (b 1151 (w
                2301 [3,5,23] l) (w 1523 [] (b 1523 l (w 3045 [3,5,7,23] l))))) (w 1151 [] (b 1151 (w 2301 [3,23] l) (w 1523 []
                l))))))) (w 761 [3,5,7] (b 761 (w 1123 [3,13] (b 1123 (w 2245 [3,5,7,23] l) (w 2245 [3,5,7,23] l))) (w 1123
                [3,5,13] (b 1123 (w 1151 [] (b 1151 (w 2301 [3,5,7,23] l) (w 1523 [5] l))) (w 1151 [] (b 1151 l (w 1523 [5]
                l)))))))))))))))
              exact run t [281,257,211,127,11,43,47,53] [191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h257 (keepPresent h211 (keepPresent h127 hX)))) (by decide) (keepAbsent h191 (keepAbsent h107 hY)) (more (y := 281) (more (y := 257) (more (y := 211) (more (y := 127) hN))))
            ·
              by_cases h383 : 383 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [11] (w 385 [3,7,11] (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 761 [] (b
                  761 (w 1521 [3,13,29] (w 1531 [3] l)) (w 1521 [3,5,13,29] (w 1523 [] (b 1523 l (w 1531 [] l)))))) (w 751 [5] (b
                  751 (w 761 [] (b 761 (w 1521 [3,13,19,29] (w 1531 [3] (b 1531 (w 3061 [3,5,17,23] l) (w 2297 [3,5,23] l)))) (w
                  1151 [3,5,13,29] (b 1151 (w 1531 [19] (b 1531 (w 3061 [3,23] l) (w 3061 [3,23] l))) (w 1523 [19] (b 1523 (w 1531
                  [] (b 1531 (w 3061 [3,5,23] l) (w 2297 [3,5,23] l))) (w 1531 [] (b 1531 (w 3061 [3,5,7,11,23] l) (w 2297
                  [3,5,23] l))))))))) (w 761 [] (b 761 (w 1521 [3,7,13,29] l) (w 1151 [3,5,7,13,29] (b 1151 (w 1531 [3] l) (w 1523
                  [3] l))))))))) (w 563 [3,7] (b 563 (w 761 [] (b 761 (w 1521 [3,13] l) (w 1521 [3,5,13] l))) (w 751 [5] (b 751 (w
                  761 [] (b 761 (w 1521 [3,5,13,19] l) (w 1151 [3,5,13] (b 1151 (w 1531 [19] l) (w 1523 [5,19] l))))) (w 761 [] (b
                  761 (w 1521 [3,5,7,13] l) (w 1151 [3,5,7,13] (b 1151 (w 1531 [3] l) (w 1523 [3,5] l))))))))))))))))
                exact run t [383,257,211,127,11,43,47,53] [281,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h383 (keepPresent h257 (keepPresent h211 (keepPresent h127 hX)))) (by decide) (keepAbsent h281 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 383) (more (y := 257) (more (y := 211) (more (y := 127) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [11] (w 385 [3,5,7,11] (w 421 [] (b 421 (w 431 [] (b 431 (w 751 [3,7] (b
                  751 (w 1501 [3,5,13,29] l) (w 1501 [3,5,13,29] l))) (w 563 [3,7] (b 563 (w 761 [5] (b 761 (w 1521 [3,13,29] l)
                  (w 1151 [3,5,13,29] (b 1151 l (w 1523 [] l))))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1151 [3,13,29] (b 1151 (w
                  2301 [3,19,23] l) (w 2301 [3,5,19,23] l))) (w 863 [13,29] (b 863 (w 1725 [3,5,13,19] l) (w 1151 [3,5,13] (b 1151
                  (w 1523 [19] l) (w 1523 [19] l))))))) (w 761 [] (b 761 (w 1151 [3,5,7,13,29] (b 1151 l (w 2301 [3,5,19,23] l)))
                  (w 863 [5,13,29] (b 863 (w 1725 [3,5,13] l) (w 1151 [3,5,7,13] (b 1151 l (w 1523 [3] l))))))))))))) (w 431 [] (b
                  431 (w 751 [3,7] (b 751 (w 1501 [3,5,13] l) (w 1501 [3,5,13] l))) (w 563 [3,7] (b 563 (w 761 [5] (b 761 (w 1521
                  [3,5,13] l) (w 1151 [3,5,13] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1151 [3,13] l) (w 863 [3,13] (b 863 (w
                  1725 [3,5,7,13,19] l) (w 1151 [3,5,13] l))))) (w 761 [] (b 761 (w 1151 [3,5,7,13] l) (w 863 [3,5,13] (b 863 (w
                  1725 [3,5,7,13] l) (w 1151 [3,5,7,13] l))))))))))))))))))
                exact run t [257,211,127,11,43,47,53] [383,281,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h257 (keepPresent h211 (keepPresent h127 hX))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 257) (more (y := 211) (more (y := 127) hN)))
          ·
            by_cases h281 : 281 ∈ P
            ·
              by_cases h383 : 383 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,7,11] (w 421 [] (b 421 (w 761 [3,5,7] (b 761 (w 1031
                  [3,13,29] (b 1031 (w 1123 [] (b 1123 (w 1531 [3] l) (w 1531 [3] l))) (w 1123 [] (b 1123 (w 1531 [3,5] (b 1531 (w
                  2063 [3,5,23] l) (w 2063 [3,5,23] l))) (w 1531 [3,5] l))))) (w 773 [3,13] (b 773 (w 1123 [3,5,29] (b 1123 (w
                  1531 [] l) (w 1531 [] l))) (w 1031 [3,5,29] (b 1031 (w 1123 [] (b 1123 (w 1523 [] l) (w 1523 [] l))) (w 1123 []
                  (b 1123 (w 1151 [] (b 1151 (w 1531 [5] l) (w 1523 [5] (b 1523 l (w 1531 [] (b 1531 (w 2063 [3,5,7,23] l) (w 2063
                  [3,5,7,23] l))))))) (w 1151 [] (b 1151 (w 1531 [5] l) (w 1523 [5] l))))))))))) (w 761 [3,5,7] (b 761 (w 1031
                  [3,13] (b 1031 (w 1123 [] l) (w 1123 [] (b 1123 (w 1531 [3,5] l) (w 1531 [3,5] l))))) (w 773 [3,13] (b 773 (w
                  1123 [3,5] l) (w 1031 [3,5] (b 1031 (w 1123 [] (b 1123 (w 1523 [5] l) (w 1523 [5] l))) (w 1123 [] (b 1123 (w
                  1151 [] (b 1151 (w 1531 [5] l) (w 1523 [5] l))) (w 1151 [] (b 1151 l (w 1523 [5] l))))))))))))))))))
                exact run t [383,281,211,127,11,43,47,53] [257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h383 (keepPresent h281 (keepPresent h211 (keepPresent h127 hX)))) (by decide) (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 383) (more (y := 281) (more (y := 211) (more (y := 127) hN))))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 421 [] (b 421 (w 431 [] (b 431 (w 861
                  [3,7,29] (w 1123 [3,5] l)) (w 761 [3,5,7] (b 761 (w 773 [13] (b 773 (w 1123 [3,29] l) (w 1031 [3,29] (b 1031 (w
                  1123 [] l) (w 1123 [] (b 1123 (w 1151 [] (b 1151 (w 2301 [3,5,23] l) (w 2063 [3,5,7,23] l))) (w 1151 [] (b 1151
                  l (w 2063 [3,5,7,23] l))))))))) (w 773 [13] (b 773 (w 1123 [3,5,29] l) (w 863 [29] (b 863 (w 1123 [3,5] l) (w
                  1031 [3,5] (b 1031 (w 1123 [] (b 1123 (w 1151 [] (b 1151 l (w 1523 [] l))) (w 1151 [] l))) (w 1123 [] (b 1123 (w
                  1151 [] (b 1151 (w 1523 [5] l) (w 1523 [5] l))) (w 1151 [] (b 1151 l (w 1523 [5] l))))))))))))))) (w 431 [] (b
                  431 (w 861 [3,7] (w 1123 [3,5] l)) (w 761 [3,5,7] (b 761 (w 773 [13] (b 773 (w 1123 [3] l) (w 1031 [3] l))) (w
                  773 [13] (b 773 (w 1123 [3,5] l) (w 863 [3] (b 863 l (w 1031 [3,5] l))))))))))))))))
                exact run t [281,211,127,11,43,47,53] [383,257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h281 (keepPresent h211 (keepPresent h127 hX))) (by decide) (keepAbsent h383 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 281) (more (y := 211) (more (y := 127) hN)))
            ·
              by_cases h383 : 383 ∈ P
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 431 [] (b 431 (w 751 [3,7] (b 751 (w 1501
                    [3,5,29] l) (w 1501 [3,5,29] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,13,29] (b 1031 (w 1531
                    [3] l) (w 1531 [3,5] l))) (w 773 [3,13] (b 773 (w 1531 [3,5,29] l) (w 1031 [3,5,29] (b 1031 (w 1523 [3] l) (w
                    1151 [3] (b 1151 (w 1531 [5] l) (w 1523 [5] l))))))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [3,13] (b 773
                    (w 1531 [3,19,29] l) (w 1031 [3,29] (b 1031 (w 1531 [3,19] l) (w 1151 [] (b 1151 (w 1531 [3,5,19] l) (w 1531
                    [3,5,19] l))))))) (w 773 [3,13] (b 773 (w 1523 [3,5,19,29] l) (w 863 [29] (b 863 (w 1531 [3,5,19] l) (w 1031
                    [3,5] (b 1031 (w 1151 [] (b 1151 (w 1531 [19] l) (w 1523 [19] l))) (w 1151 [] (b 1151 (w 1523 [5,19] l) (w 1523
                    [5,19] l))))))))))) (w 761 [] (b 761 (w 773 [3,13] (b 773 (w 1531 [3,29] l) (w 1031 [3,5,29] (b 1031 (w 1531
                    [3,7] l) (w 1151 [7] (b 1151 l (w 1531 [3,5] l))))))) (w 773 [3,13] (b 773 (w 1523 [3,5,7,29] l) (w 863 [5,29]
                    (b 863 (w 1531 [3,5] l) (w 1031 [3,5] (b 1031 (w 1151 [7] (b 1151 l (w 1523 [3] l))) (w 1151 [7] (b 1151 (w 1523
                    [3,5] l) (w 1523 [3,5] l))))))))))))))))))))))
                  exact run t [421,383,211,127,11,43,47,53] [281,257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h383 (keepPresent h211 (keepPresent h127 hX)))) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 421) (more (y := 383) (more (y := 211) (more (y := 127) hN))))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 385 [3,5,7,11] (w 431 [] (b 431 (w 751 [3,7] (b 751 (w 1501
                    [3,5] l) (w 1501 [3,5] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,13] (b 1031 l (w 1531 [3,5]
                    l))) (w 773 [3,13] (b 773 (w 1531 [3,5] l) (w 1031 [3,5] (b 1031 l (w 1151 [3] l))))))) (w 751 [3,5] (b 751 (w
                    761 [] (b 761 (w 773 [3,13] (b 773 (w 1531 [3,19] l) (w 1031 [3] (b 1031 (w 1531 [3,5,19] l) (w 1151 [] l)))))
                    (w 773 [3,13] (b 773 (w 1523 [3,5,19] l) (w 863 [3] (b 863 (w 1531 [3,5,19] l) (w 1031 [3,5] (b 1031 (w 1151 []
                    l) (w 1151 [] (b 1151 l (w 1523 [5,19] l))))))))))) (w 761 [] (b 761 (w 773 [3,13] (b 773 (w 1531 [3] l) (w 1031
                    [3,5] (b 1031 l (w 1151 [7] l))))) (w 773 [3,13] (b 773 (w 1523 [3,5,7] l) (w 863 [3,5] (b 863 (w 1531 [3,5] l)
                    (w 1031 [3,5] (b 1031 l (w 1151 [7] l))))))))))))))))))))
                  exact run t [383,211,127,11,43,47,53] [421,281,257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h383 (keepPresent h211 (keepPresent h127 hX))) (by decide) (keepAbsent h421 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))))) (more (y := 383) (more (y := 211) (more (y := 127) hN)))
              ·
                by_cases h421 : 421 ∈ P
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 385 [3,5,7,11,17] (w 431 [] (b 431 (w 563 [3,5,7] (b 563 (w
                    1125 [3,5,29] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19,29] l) (w 1031 [3,5,13,29] (b 1031 l (w 1523
                    [5,19] l))))) (w 761 [] (b 761 (w 1521 [3,5,29] l) (w 1031 [3,5,13,29] l))))))) (w 563 [3,5,7] (b 563 (w 761
                    [3,5] (b 761 (w 773 [13] (b 773 (w 1545 [3,29] l) (w 1031 [3,29] l))) (w 773 [13] (b 773 (w 1523 [3,5,29] l) (w
                    863 [29] (b 863 (w 1725 [3,5] l) (w 1031 [3,5] (b 1031 l (w 1151 [3] l))))))))) (w 647 [5] (b 647 (w 751 [3] (b
                    751 (w 1501 [3,5,29] l) (w 1501 [3,5,29] l))) (w 751 [3] (b 751 (w 761 [] (b 761 (w 773 [13] (b 773 (w 1545
                    [3,5,19,29] l) (w 863 [29] (b 863 (w 1725 [3,5,19] l) (w 1031 [3] (b 1031 (w 1151 [] l) (w 1151 [] l))))))) (w
                    773 [13] (b 773 (w 1151 [3,5,29] l) (w 863 [29] (b 863 (w 1031 [3,5] l) (w 1031 [3,5] (b 1031 (w 1151 [] l) (w
                    1151 [] l))))))))) (w 761 [] (b 761 (w 773 [13] (b 773 (w 1545 [3,5,7,29] l) (w 863 [5,29] (b 863 l (w 1031 [3]
                    (b 1031 l (w 1151 [7] l))))))) (w 773 [13] (b 773 (w 1151 [3,5,7,29] l) (w 863 [5,29] (b 863 (w 1031 [3,5] l) (w
                    1031 [3,5] (b 1031 l (w 1151 [7] l))))))))))))))))))))))
                  exact run t [421,211,127,11,43,47,53] [383,281,257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h421 (keepPresent h211 (keepPresent h127 hX))) (by decide) (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY))))) (more (y := 421) (more (y := 211) (more (y := 127) hN)))
                ·
                  let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                    (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 385 [3,5,7,11,17] (w 431 [] (b 431 (w 563 [3,5,7] (b 563 (w
                    1125 [3,5] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w 1521 [3,5,19] l) (w 1031 [3,5,13] l))) (w 761 [] (b 761 (w
                    1521 [3,5] l) (w 1031 [3,5,13] l))))))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 773 [13] (b 773 l (w 1031
                    [3] l))) (w 773 [13] (b 773 (w 1523 [3,5] l) (w 863 [3] (b 863 l (w 1031 [3,5] l))))))) (w 647 [5] (b 647 (w 751
                    [3] l) (w 751 [3] (b 751 (w 761 [] (b 761 (w 773 [13] (b 773 (w 1545 [3,5,19] l) (w 863 [3] (b 863 l (w 1031 [3]
                    l))))) (w 773 [13] (b 773 (w 1151 [3,5] l) (w 863 [3] (b 863 l (w 1031 [3,5] l))))))) (w 761 [] (b 761 (w 773
                    [13] (b 773 l (w 863 [3,5] (b 863 l (w 1031 [3] l))))) (w 773 [13] (b 773 (w 1151 [3,5,7] l) (w 863 [3,5] (b 863
                    l (w 1031 [3,5] l))))))))))))))))))))
                  exact run t [211,127,11,43,47,53] [421,383,281,257,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                    (keepPresent h211 (keepPresent h127 hX)) (by decide) (keepAbsent h421 (keepAbsent h383 (keepAbsent h281 (keepAbsent h257 (keepAbsent h191 (keepAbsent h107 hY)))))) (more (y := 211) (more (y := 127) hN))
        ·
          by_cases h257 : 257 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 281 [3,5,11] (b 281 (w 317 [7] (b 317 (w 383 [] (b 383 (w 765
              [3,7] (w 1123 [3,5,13] l)) (w 761 [3,7] (b 761 (w 1123 [3,13] l) (w 1123 [3,5,13] l))))) (w 383 [] (b 383 (w 761
              [3,5,7] (b 761 (w 1123 [3,7,13] l) (w 1123 [3,5,7,13] l))) (w 761 [3,5,7] (b 761 (w 1123 [3,7,13] l) (w 953
              [7,13] l))))))) (w 317 [7] (b 317 (w 383 [3] (b 383 (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w 751 [3] (b 751 (w
              761 [] (b 761 (w 1521 [3,7,13,19] l) (w 1521 [3,5,7,13,19] l))) (w 761 [] (b 761 (w 1521 [3,7,13] l) (w 1521
              [3,5,7,13] l))))))) (w 563 [3,7] (b 563 (w 761 [3] (b 761 (w 1521 [3,7,13] l) (w 1521 [3,5,7,13] l))) (w 751
              [3,5] (b 751 (w 761 [] (b 761 (w 1521 [3,7,13,19] l) (w 1151 [3,5,13] l))) (w 761 [] (b 761 (w 1521 [3,7,13] l)
              (w 1151 [3,5,7,13] l))))))))) (w 383 [3] (b 383 (w 563 [3,7] (b 563 (w 761 [5] (b 761 (w 1521 [3,7,13] l) (w
              1521 [3,5,7,13,31] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 1521 [3,7,13,19,31] l) (w 953 [3,7,13] (b 953 l (w
              1151 [3,5,13] l))))) (w 761 [] (b 761 (w 1521 [3,7,13,31] l) (w 953 [3,5,7,13] l))))))) (w 431 [3] (b 431 (w 751
              [3,7] l) (w 563 [3,7] (b 563 (w 761 [5] (b 761 l (w 953 [7,13] l))) (w 751 [5] (b 751 (w 761 [] (b 761 (w 953
              [7,13] l) (w 863 [7,13] (b 863 l (w 953 [] l))))) (w 761 [] (b 761 (w 953 [5,7,13] l) (w 863 [5,7,13]
              l)))))))))))))))))))
            exact run t [257,127,11,43,47,53] [211,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
              (keepPresent h257 (keepPresent h127 hX)) (by decide) (keepAbsent h211 (keepAbsent h191 (keepAbsent h107 hY))) (more (y := 257) (more (y := 127) hN))
          ·
            by_cases h281 : 281 ∈ P
            ·
              let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 317 [3,5,7,11] (b 317 (w 383 [7] (b 383 (w 761 [3,5,7] (b 761
                (w 1123 [3] l) (w 1031 [3,5,13] l))) (w 761 [3,5,7] (b 761 (w 1031 [3,13] l) (w 773 [13] (b 773 l (w 1031 [3,5]
                l))))))) (w 383 [7] (b 383 (w 761 [3,5,7] (b 761 (w 1031 [3,7,13] l) (w 773 [3,13] (b 773 l (w 953 [7] l))))) (w
                431 [3] (b 431 (w 861 [3,7] l) (w 761 [3,5,7] (b 761 (w 773 [13] l) (w 773 [13] (b 773 l (w 863 [7]
                l)))))))))))))))
              exact run t [281,127,11,43,47,53] [257,211,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                (keepPresent h281 (keepPresent h127 hX)) (by decide) (keepAbsent h257 (keepAbsent h211 (keepAbsent h191 (keepAbsent h107 hY)))) (more (y := 281) (more (y := 127) hN))
            ·
              by_cases h317 : 317 ∈ P
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 383 [3,5,7,11] (b 383 (w 563 [3,5,7] (b 563 (w 761 [3] (b 761
                  (w 1521 [3,5,7] l) (w 1031 [3,5,13] l))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 1031 [3,13] l) (w 773 [3,13] (b
                  773 (w 1531 [3,5,7,19] l) (w 1031 [3,5] l))))) (w 761 [] (b 761 (w 1031 [3,13] l) (w 773 [3,13] (b 773 l (w 1031
                  [3,5] l))))))))) (w 431 [] (b 431 (w 751 [3,7] l) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 l (w 773 [13] l)))
                  (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [13] (b 773 l (w 1031 [3] l))) (w 773 [13] (b 773 l (w 863 [] l)))))
                  (w 761 [] (b 761 l (w 773 [13] (b 773 l (w 863 [5] l)))))))))))))))))
                exact run t [317,127,11,43,47,53] [281,257,211,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h317 (keepPresent h127 hX)) (by decide) (keepAbsent h281 (keepAbsent h257 (keepAbsent h211 (keepAbsent h191 (keepAbsent h107 hY))))) (more (y := 317) (more (y := 127) hN))
              ·
                let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
                  (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 383 [3,5,7,11,17] (b 383 (w 431 [3] (b 431 (w 751 [3,7] (b
                  751 (w 1501 [3,5,7] l) (w 1501 [3,5,7] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] (b 761 (w 1031 [3,7,13] l) (w 773
                  [3,13] (b 773 l (w 953 [7] l))))) (w 751 [3,5] (b 751 (w 761 [] (b 761 (w 773 [3,13] (b 773 l (w 953 [7] l))) (w
                  773 [3,13] (b 773 (w 1523 [3,5,7,19,31] l) (w 863 [7] (b 863 l (w 953 [] l))))))) (w 761 [] (b 761 (w 773 [3,13]
                  (b 773 l (w 953 [5,7] l))) (w 773 [3,13] (b 773 l (w 863 [5,7] l))))))))))) (w 431 [3] (b 431 (w 563 [3,5,7] (b
                  563 (w 1125 [3,5,7] l) (w 751 [3,5] l))) (w 563 [3,5,7] (b 563 (w 761 [3,5] l) (w 647 [5] (b 647 l (w 751 [3] (b
                  751 (w 761 [] (b 761 (w 773 [13] (b 773 l (w 863 [7] l))) (w 773 [13] (b 773 l (w 863 [7] l))))) (w 761 [] (b
                  761 l (w 773 [13] (b 773 l (w 863 [5,7] l)))))))))))))))))))
                exact run t [127,11,43,47,53] [317,281,257,211,191,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
                  (keepPresent h127 hX) (by decide) (keepAbsent h317 (keepAbsent h281 (keepAbsent h257 (keepAbsent h211 (keepAbsent h191 (keepAbsent h107 hY)))))) (more (y := 127) hN)
    ·
      by_cases h191 : 191 ∈ P
      ·
        by_cases h211 : 211 ∈ P
        ·
          by_cases h257 : 257 ∈ P
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [11] (w 281 [3] (b 281 (w 383 [3] (b 383 (w 421 [] (b 421 (w 841 [3,7] (w
              1123 [3,13,29] (b 1123 (w 1531 [3] l) (w 1531 [3] l)))) (w 841 [3,7] (w 1123 [3,13] l)))) (w 421 [] (b 421 (w
              841 [3,7,13] (w 1123 [3,13,29] l)) (w 841 [3,7,13] (w 1123 [3,13] l)))))) (w 383 [3,7] (b 383 (w 421 [] (b 421
              (w 563 [3,7] (b 563 (w 1125 [3,7,13,29] l) (w 751 [] (b 751 (w 1501 [3,5,7,13,29] l) (w 1501 [3,5,7,13,29]
              l))))) (w 563 [3,7] (b 563 (w 1125 [3,7,13] l) (w 751 [] (b 751 (w 1501 [3,5,7,13] l) (w 1501 [3,5,7,13]
              l))))))) (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 1125 [3,7,13,29] l) (w 751 [5] (b 751 (w 1151 [3,5,7,13,29] l)
              (w 1151 [3,5,7,13,29] l))))) (w 563 [3,7] (b 563 (w 1125 [3,7,13] l) (w 751 [5] (b 751 (w 1151 [3,5,7,13] l) (w
              1151 [3,5,7,13] l)))))))))))))))
            exact run t [257,211,191,11,43,47,53] [127,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
              (keepPresent h257 (keepPresent h211 (keepPresent h191 hX))) (by decide) (keepAbsent h127 (keepAbsent h107 hY)) (more (y := 257) (more (y := 211) (more (y := 191) hN)))
          ·
            let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
              (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 281 [3,5] (b 281 (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 841
              [3,5,7,13] (w 1031 [3,29] (b 1031 l (w 1123 [] l)))) (w 841 [3,5,7,13] (w 1031 [3] l)))) (w 421 [] (b 421 (w 773
              [3,5,7,13] (b 773 l (w 1031 [3,29] l))) (w 773 [3,5,7,13] (b 773 l (w 1031 [3] l))))))) (w 383 [3,7] (b 383 (w
              421 [] (b 421 (w 563 [5,7] (b 563 (w 1031 [3,7,13,29] l) (w 751 [3,5] (b 751 (w 773 [3,7,13] (b 773 (w 1531
              [3,19,29] l) (w 1031 [3,29] (b 1031 l (w 1151 [5] l))))) (w 773 [3,7,13] (b 773 (w 1531 [3,29] l) (w 1031
              [3,5,29] l))))))) (w 563 [5,7] (b 563 (w 1031 [3,7,13] l) (w 751 [3,5] (b 751 (w 773 [3,7,13] (b 773 l (w 1031
              [3] l))) (w 773 [3,7,13] (b 773 l (w 1031 [3,5] l))))))))) (w 421 [] (b 421 (w 431 [] (b 431 (w 751 [3,7] l) (w
              563 [5,7] (b 563 (w 773 [3,5,7,13] (b 773 l (w 1031 [3,29] l))) (w 751 [3,5] (b 751 (w 773 [7,13] (b 773 l (w
              863 [29] (b 863 l (w 1031 [3] l))))) (w 773 [7,13] (b 773 l (w 863 [5,29] l))))))))) (w 431 [] (b 431 (w 751
              [3,7] l) (w 563 [5,7] (b 563 (w 773 [3,5,7,13] l) (w 751 [3,5] (b 751 (w 773 [7,13] (b 773 l (w 863 [3] l))) (w
              773 [7,13] l)))))))))))))))))
            exact run t [211,191,11,43,47,53] [257,127,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
              (keepPresent h211 (keepPresent h191 hX)) (by decide) (keepAbsent h257 (keepAbsent h127 (keepAbsent h107 hY))) (more (y := 211) (more (y := 191) hN))
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,11] (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 317 [] (b 317 (w 633 [3,7]
            (w 1123 [3,7,13] l)) (w 383 [3] (b 383 (w 765 [3,7] l) (w 765 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3] (b 383
            (w 751 [3,7] l) (w 563 [3,7] (b 563 (w 1125 [3,7,13] l) (w 751 [3] l))))) (w 383 [3] (b 383 (w 563 [3,7] (b 563
            (w 1125 [3,7,13] l) (w 751 [5] l))) (w 563 [3,7] (b 563 (w 1125 [3,5,7,13] l) (w 751 [5] l))))))))) (w 281 [] (b
            281 (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 765 [3,7] l) (w 765 [3,5,7] l))) (w 383 [3,7] (b 383 (w 765 [3,5,7]
            l) (w 765 [3,5,7] l))))) (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 563 [5,7] (b 563 (w 1125 [3,7] l) (w 751 [3]
            l))) (w 563 [5,7] (b 563 (w 1031 [3,7,13] l) (w 751 [3,5] l))))) (w 383 [3,7] (b 383 (w 563 [3,5,7] (b 563 (w
            1031 [3,5,7,13] l) (w 751 [3,5] l))) (w 431 [3] (b 431 (w 751 [3,7] l) (w 563 [5,7] (b 563 (w 773 [3,5,7,13] l)
            (w 751 [3,5] l)))))))))))))))))
          exact run t [191,11,43,47,53] [211,127,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
            (keepPresent h191 hX) (by decide) (keepAbsent h211 (keepAbsent h127 (keepAbsent h107 hY))) (more (y := 191) hN)
      ·
        by_cases h211 : 211 ∈ P
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 383 [7] (b 383 (w 421 []
            (b 421 (w 841 [3,7,13] (w 1123 [3,13,29] l)) (w 841 [3,7,13] l))) (w 421 [] (b 421 (w 841 [3,5,7,13] l) (w 841
            [3,5,7,13] l))))) (w 383 [3,7] (b 383 (w 421 [] (b 421 (w 563 [3,7] (b 563 (w 1125 [3,13,29] l) (w 751 [5] (b
            751 (w 1151 [3,13,29] l) (w 1151 [3,5,7,13,29] l))))) (w 563 [3,7] (b 563 (w 1125 [3,13] l) (w 751 [5] l))))) (w
            421 [] (b 421 (w 431 [] (b 431 (w 751 [3,7] l) (w 563 [3,7] (b 563 (w 1125 [3,5,13,29] l) (w 751 [5] l))))) (w
            431 [] (b 431 (w 751 [3,7] l) (w 563 [3,7] (b 563 (w 1125 [3,5,13] l) (w 751 [5] l))))))))))) (w 281 [] (b 281
            (w 383 [7] (b 383 (w 421 [] (b 421 (w 773 [3,5,7,13] (b 773 l (w 1031 [3,29] l))) (w 773 [3,5,7,13] l))) (w 421
            [] (b 421 (w 431 [] (b 431 (w 861 [3,7,29] l) (w 773 [3,5,7,13] l))) (w 431 [] (b 431 (w 861 [3,7] l) (w 773
            [3,5,7,13] l))))))) (w 383 [3,7,17] (b 383 (w 421 [] (b 421 (w 431 [] (b 431 (w 751 [3,7] l) (w 563 [5,7] (b 563
            (w 773 [3,5,13] l) (w 751 [3,5] l))))) (w 431 [] (b 431 (w 751 [3,7] l) (w 563 [5,7] (b 563 (w 773 [3,5,13] l)
            (w 751 [3,5] l))))))) (w 421 [] (b 421 (w 431 [] (b 431 (w 563 [5,7] (b 563 l (w 751 [3] l))) (w 563 [5,7] (b
            563 (w 773 [3,5,13] l) (w 647 [5] (b 647 l (w 751 [3] l))))))) (w 431 [] (b 431 (w 563 [5,7] l) (w 563 [5,7] (b
            563 (w 773 [3,5,13] l) (w 647 [5] l)))))))))))))))))
          exact run t [211,11,43,47,53] [191,127,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
            (keepPresent h211 hX) (by decide) (keepAbsent h191 (keepAbsent h127 (keepAbsent h107 hY))) (more (y := 211) hN)
        ·
          let t : BinaryTree (Sum (ℕ × List ℕ) (Option ℕ)) :=
            (w 25 [3] (w 49 [5] (w 97 [3,5] (w 193 [3,7,11] (w 257 [3,5] (b 257 (w 281 [] (b 281 (w 317 [7] (b 317 (w 383 []
            (b 383 (w 765 [3,7] l) (w 765 [3,7] l))) (w 383 [] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))))) (w 317 [7] (b
            317 (w 383 [3] (b 383 (w 563 [3,7] (b 563 l (w 751 [3] l))) (w 563 [3,7] l))) (w 383 [3] (b 383 (w 563 [3,7] (b
            563 l (w 751 [5] l))) (w 431 [3] (b 431 (w 751 [3,7] l) (w 563 [3,7] l))))))))) (w 281 [] (b 281 (w 317 [7] (b
            317 (w 383 [7] (b 383 (w 765 [3,5,7] l) (w 765 [3,5,7] l))) (w 383 [7] (b 383 (w 765 [3,5,7] l) (w 431 [3] (b
            431 (w 861 [3,7] l) (w 773 [3,5,7,13] l))))))) (w 317 [7] (b 317 (w 383 [3,7] (b 383 (w 563 [5,7] (b 563 l (w
            751 [3,5] l))) (w 431 [] (b 431 l (w 563 [5,7] l))))) (w 383 [3,7,17] (b 383 (w 431 [3] (b 431 (w 751 [3,7] l)
            (w 563 [5,7] (b 563 l (w 751 [3,5] l))))) (w 431 [3] (b 431 (w 563 [5,7] l) (w 563 [5,7] l)))))))))))))))
          exact run t [11,43,47,53] [211,191,127,107,5,7,13,17,19,103,617,398581,23,31,71] 13 (by decide +kernel)
            hX (by decide) (keepAbsent h211 (keepAbsent h191 (keepAbsent h127 (keepAbsent h107 hY)))) hN

end OMA.WeightCertificates
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

namespace OMA.WeightCertificates

theorem strip_core {a e u v k : ℕ} {P D : Finset ℕ} (hk : 0 < k) (hD : D ⊆ P)
    (E : (2^a+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
    (hL : (1+3^e)*∏ p ∈ D, (p+1) = u*k) (hR : 3^e*∏ p ∈ D, p = v*k) :
    (2^a+1)*u*∏ p ∈ P \ D, (p+1) = 2^(a+1)*v*∏ p ∈ P \ D, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hD,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hD] at E
  apply Nat.eq_of_mul_eq_mul_right hk
  calc (2^a+1)*u*(∏ p ∈ P \ D, (p+1))*k =
      (2^a+1)*(u*k)*∏ p ∈ P \ D, (p+1) := by ring
    _ = 2^(a+1)*(v*k)*∏ p ∈ P \ D, p := by rw [← hL,← hR]; nlinarith only [E]
    _ = (2^(a+1)*v*(∏ p ∈ P \ D, p))*k := by ring

theorem limited_threes {a u v k : ℕ} {P : Finset ℕ} (hv : v ≠ 0)
    (hvk : v.factorization 3 = k) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*u*∏ p ∈ P, (p+1) = 2^(a+1)*v*∏ p ∈ P, p) :
    ¬3^(k+1) ∣ ∏ p ∈ P, (p+1) := by
  intro h
  have hd : 3^(k+1) ∣ 2^(a+1)*v*∏ p ∈ P, p := h.trans (E ▸ dvd_mul_left _ _)
  have hnq (q : ℕ) (hq : q ∈ P) : q ≠ 0 := (hP q hq).1.ne_zero
  have hnp := Finset.prod_ne_zero_iff.mpr hnq
  have hq0 (q : ℕ) (hq : q ∈ P) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hP q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have bound := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp hd
  rw [Nat.factorization_mul (by positivity) hnp, Nat.factorization_mul (by positivity) hv,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_prod_apply hnq,
    Finset.sum_eq_zero hq0,htwo,hvk] at bound
  omega

theorem core_11 {P : Finset ℕ} {a : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P, p) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have p67 : 67 ∈ P := s7 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 : 661 ∈ P := s7 661 (by norm_num) (by decide) (by decide) (by decide)
  have p17 : 17 ∈ P := s1 17 (by norm_num) (by decide) (by decide) 67 p67 (by decide)
  have p331 : 331 ∈ P := s1 331 (by norm_num) (by decide) (by decide) 661 p661 (by decide)
  have p83 : 83 ∈ P := s1 83 (by norm_num) (by decide) (by decide) 331 p331 (by decide)
  have p7 : 7 ∈ P := s1 7 (by norm_num) (by decide) (by decide) 83 p83 (by decide)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨p7, p17, p67, p83, p331, p661⟩

theorem core_13 {P : Finset ℕ} {a : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P, (p+1) = 2^(a+1)*3^13*∏ p ∈ P, p) :
    ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have p398581 : 398581 ∈ P := s7 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 : 17 ∈ P := s1 17 (by norm_num) (by decide) (by decide) 398581 p398581 (by decide)
  have p19 : 19 ∈ P := s1 19 (by norm_num) (by decide) (by decide) 398581 p398581 (by decide)
  have p617 : 617 ∈ P := s1 617 (by norm_num) (by decide) (by decide) 398581 p398581 (by decide)
  have p103 : 103 ∈ P := s1 103 (by norm_num) (by decide) (by decide) 617 p617 (by decide)
  have p13 : 13 ∈ P := s1 13 (by norm_num) (by decide) (by decide) 103 p103 (by decide)
  have p7 : 7 ∈ P := s1 7 (by norm_num) (by decide) (by decide) 13 p13 (by decide)
  have p5 : 5 ∈ P := s1 5 (by norm_num) (by decide) (by decide) 19 p19 (by decide)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨p5, p7, p13, p17, p19, p103, p617, p398581⟩

theorem core_19 {P : Finset ℕ} {a : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^19)*∏ p ∈ P, (p+1) = 2^(a+1)*3^19*∏ p ∈ P, p) :
    ({23,31} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^19 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have p2851 : 2851 ∈ P := s7 2851 (by norm_num) (by decide) (by decide) (by decide)
  have p23 : 23 ∈ P := s1 23 (by norm_num) (by decide) (by decide) 2851 p2851 (by decide)
  have p31 : 31 ∈ P := s1 31 (by norm_num) (by decide) (by decide) 2851 p2851 (by decide)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨p23, p31⟩


end OMA.WeightCertificates
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
namespace OMA.WeightCertificates

set_option maxRecDepth 5000 in
theorem classify11 {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P, p)
    (ha : 262 ≤ a) : 5 ∈ P ∧ 11 ∈ P ∧ (23 ∈ P ∨ 31 ∈ P) := by
  let D : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ D
  have hd := core_11 hP E
  have src := strip_core (k := 3909246660963) (u := 8192) (v := 6561)
    (by decide) hd E (by decide +kernel) (by decide +kernel)
  have qP {p : ℕ} (hp : p ∈ Q) : p ∈ P := Finset.sdiff_subset hp
  have q2 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 := hP p (qP hp)
  have q3 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 3 :=
    ⟨(q2 p hp).1, fun ep => h3 (ep ▸ qP hp)⟩
  have miss (p : ℕ) (hp : p ∈ D) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have hv : (6561 : ℕ) = 3^8 := by decide
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 6561) : c ∈ ({3} : Finset ℕ) := by
    rw [hv] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  obtain ⟨f1,_,f3,_,_,f6,_,_⟩ := facts q2 hK src
  have nt {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := fun h => hc (Finset.mem_singleton.mp h)
  have s1 c hc h2 h3 := f1 c hc h2 (nt h3)
  have s3 c hc h2 h3 := f3 c hc h2 (nt h3)
  have s6 c hc h2 h3 := f6 c hc h2 (nt h3)
  have led := limited_threes (k := 8) (by decide) (by decide +kernel) q3 src
  have g5 : 5 ∈ Q := by
    by_contra h5
    apply e11_no5 q2 src s1 s3 s6 led ha
    · simp
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([5] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl
        exact h5
    · intro p hp lt
      have test : ∀ i : Fin 5, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  have g11 : 11 ∈ Q := by
    by_contra h11
    apply e11_no11 q2 src s1 s3 s6 led ha
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact g5
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([11] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl
        exact h11
    · intro p hp lt
      have test : ∀ i : Fin 7, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([5] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  have either : 23 ∈ Q ∨ 31 ∈ Q := by
    by_contra hn
    have h23 : 23 ∉ Q := fun h => hn (Or.inl h)
    have h31 : 31 ∉ Q := fun h => hn (Or.inr h)
    apply e11_no23_31 q2 src s1 s3 s6 led ha
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact g5
      · exact g11
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([23,31] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact h23
        · exact h31
    · intro p hp lt
      have test : ∀ i : Fin 13, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([5,11] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  exact ⟨qP g5, qP g11, either.imp qP qP⟩

set_option maxRecDepth 5000 in
theorem classify13 {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P, (p+1) = 2^(a+1)*3^13*∏ p ∈ P, p)
    (ha : 262 ≤ a) (h23P : 23 ∉ P) (h31P : 31 ∉ P) : ({11,43,47,53,71} : Finset ℕ) ⊆ P := by
  let D : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let Q := P \ D
  have hd := core_13 hP E
  have src := strip_core (k := 301535131829910615) (u := 32768) (v := 19683)
    (by decide) hd E (by decide +kernel) (by decide +kernel)
  have qP {p : ℕ} (hp : p ∈ Q) : p ∈ P := Finset.sdiff_subset hp
  have q2 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 := hP p (qP hp)
  have q3 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 3 :=
    ⟨(q2 p hp).1, fun ep => h3 (ep ▸ qP hp)⟩
  have miss (p : ℕ) (hp : p ∈ D) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have hv : (19683 : ℕ) = 3^9 := by decide
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 19683) : c ∈ ({3} : Finset ℕ) := by
    rw [hv] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  obtain ⟨f1,_,f3,_,_,f6,_,_⟩ := facts q2 hK src
  have nt {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := fun h => hc (Finset.mem_singleton.mp h)
  have s1 c hc h2 h3 := f1 c hc h2 (nt h3)
  have s3 c hc h2 h3 := f3 c hc h2 (nt h3)
  have s6 c hc h2 h3 := f6 c hc h2 (nt h3)
  have led := limited_threes (k := 9) (by decide) (by decide +kernel) q3 src
  have h23 : 23 ∉ Q := fun h => h23P (qP h)
  have h31 : 31 ∉ Q := fun h => h31P (qP h)
  have g43 : 43 ∈ Q := by
    by_contra h43
    apply e13_no43 q2 src s1 s3 s6 led ha
    · simp
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([23,31,43] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact h23
        · exact h31
        · exact h43
    · intro p hp lt
      have test : ∀ i : Fin 11, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  have g11 : 11 ∈ Q := s1 11 (by decide) (by decide) (by decide) 43 g43 (by decide)
  have g47 : 47 ∈ Q := by
    by_contra h47
    apply e13_no47 q2 src s1 s3 s6 led ha
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact g11
      · exact g43
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([23,31,47] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact h23
        · exact h31
        · exact h47
    · intro p hp lt
      have test : ∀ i : Fin 13, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([11,43] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  have g53 : 53 ∈ Q := by
    by_contra h53
    apply e13_no53 q2 src s1 s3 s6 led ha
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact g11
      · exact g43
      · exact g47
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([23,31,53] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact h23
        · exact h31
        · exact h53
    · intro p hp lt
      have test : ∀ i : Fin 13, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([11,43,47] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  have g71 : 71 ∈ Q := by
    by_contra h71
    apply e13_no71 q2 src s1 s3 s6 led ha
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact g11
      · exact g43
      · exact g47
      · exact g53
    · intro p hp
      have h : p ∈ D ∨ p ∈ ([23,31,71] : List ℕ) := by
        simpa only [D, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc] using hp
      rcases h with h | h
      · exact miss p h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact h23
        · exact h31
        · exact h71
    · intro p hp lt
      have test : ∀ i : Fin 13, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
          i.val ∈ D ∨ i.val ∈ ([11,43,47,53] : List ℕ) := by decide
      exact (test ⟨p,lt⟩ (q2 p hp).1 (q2 p hp).2 (q3 p hp).2).resolve_left (fun h => miss p h hp)
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨qP g11,qP g43,qP g47,qP g53,qP g71⟩

end OMA.WeightCertificates

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

namespace Seed13

theorem odd_order_excludes {p a d : ℕ} (h8 : 8 ∣ a) (hodd : Odd d)
    (hord : ((2 : ZMod p)^8)^d = 1) (hne : (1 : ZMod p) ≠ -1) :
    ¬ p ∣ 2^a + 1 := by
  rintro h
  obtain ⟨k, rfl⟩ := h8
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hm : (2 : ZMod p)^(8*k) = -1 := eq_neg_of_add_eq_zero_left hz
  have he : ((2 : ZMod p)^(8*k))^d = 1 := by
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, pow_mul, hord, one_pow]
  rw [hm, hodd.neg_one_pow] at he
  exact hne he.symm

theorem no_two_extra {Q : Finset ℕ}
    (hb : ∑ x ∈ Q, (x+1).factorization 3 ≤ 7)
    (hc : ({47,53,71} : Finset ℕ) ⊆ Q)
    {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hd : p ≠ r)
    (hp0 : p ∉ ({47,53,71} : Finset ℕ)) (hr0 : r ∉ ({47,53,71} : Finset ℕ))
    (hmp : p % 3 = 2) (hmr : r % 3 = 2) : False := by
  let C : Finset ℕ := {47,53,71}
  have sub : insert p (insert r C) ⊆ Q :=
    insert_subset hp (insert_subset hr hc)
  have h := Finset.sum_le_sum_of_subset sub (f := fun x : ℕ => (x+1).factorization 3)
  rw [sum_insert (show p ∉ insert r C by simp [hd, C, hp0]),
    sum_insert (show r ∉ C from hr0)] at h
  have hx : ∑ x ∈ C, (x+1).factorization 3 = 6 := by decide +kernel
  have vp := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1 ≠ 0)
    (show 3 ∣ p+1 by omega)
  have vr := Nat.prime_three.factorization_pos_of_dvd (by omega : r+1 ≠ 0)
    (show 3 ∣ r+1 by omega)
  omega

end Seed13

namespace Seed13
theorem last_residue {Q : Finset ℕ} (hb : ∑ x ∈ Q, (x+1).factorization 3 = 7)
    (hc : ({47,53,71} : Finset ℕ) ⊆ Q) :
    ∃! r : ℕ, r ∈ Q \ ({47,53,71} : Finset ℕ) ∧ r % 3 = 2 := by
  let C : Finset ℕ := {47,53,71}
  have base : ∑ x ∈ C, (x+1).factorization 3 = 6 := by decide +kernel
  have split := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) hc
  change (∑ x ∈ Q \ C, (x+1).factorization 3) + (∑ x ∈ C, (x+1).factorization 3) =
    ∑ x ∈ Q, (x+1).factorization 3 at split
  have left : ∑ x ∈ Q \ C, (x+1).factorization 3 = 1 := by omega
  have pos : ∃ x ∈ Q \ C, (x+1).factorization 3 ≠ 0 := by
    by_contra! hz
    have := Finset.sum_eq_zero hz
    omega
  obtain ⟨p,hp,hv⟩ := pos
  have hd : 3 ∣ p+1 := Nat.dvd_of_factorization_pos hv
  have hm : p%3 = 2 := by omega
  refine ⟨p, ⟨hp,hm⟩, ?_⟩
  rintro q ⟨hq,hqm⟩
  by_contra hne
  exact no_two_extra hb.le hc (Finset.sdiff_subset hq) (Finset.sdiff_subset hp) hne
    (Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hp).2 hqm hm

theorem exact_three_budget {Q : Finset ℕ} {a : ℕ} (h8 : 8 ∣ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1) * 1048576 * ∏ p ∈ Q, (p+1) = 2^(a+1)*562059*∏ p ∈ Q, p) :
    ∑ x ∈ Q, (x+1).factorization 3 = 7 := by
  have pq (p : ℕ) (hp : p ∈ Q) : p ≠ 0 := (hQ p hp).1.ne_zero
  have hn := Finset.prod_ne_zero_iff.mpr pq
  have ps (p : ℕ) (_ : p ∈ Q) : p+1 ≠ 0 := Nat.succ_ne_zero p
  have hs := Finset.prod_ne_zero_iff.mpr ps
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp h).symm)
  have hz := Finset.sum_eq_zero hq0
  have ht : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hseed : (2^a+1).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have ha : 2^a % 3 = 1 := by
      obtain ⟨u,rfl⟩ := h8
      rw [pow_mul,Nat.pow_mod]
      simp
    omega
  have hk : Nat.factorization 562059 3 = 7 := by decide +kernel
  have hk' : Nat.factorization 1048576 3 = 0 := by decide +kernel
  have h := congrArg (fun w : ℕ => w.factorization 3) E
  change ((2^a+1)*1048576*∏ p ∈ Q, (p+1)).factorization 3 =
    (2^(a+1)*562059*∏ p ∈ Q, p).factorization 3 at h
  rw [Nat.factorization_mul (by positivity) hs, Nat.factorization_mul (by positivity) hn,
    Nat.factorization_mul (by positivity) (by decide : 1048576 ≠ 0),
    Nat.factorization_mul (by positivity) (by decide : 562059 ≠ 0)] at h
  simp only [Finsupp.add_apply, Nat.factorization_prod_apply ps, Nat.factorization_prod_apply pq,
    hseed, ht, hk, hk', hz, zero_add, add_zero] at h
  exact h



end Seed13
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
namespace OMA.WeightCertificates

theorem unique_residue_prime {F : ℕ} (hm : F%3=2)
    (hsq : ∀ q : ℕ, q.Prime → q%3=2 → ¬q*q ∣ F)
    (hthree : ∀ p r s : ℕ, p.Prime → r.Prime → s.Prime →
      p%3=2 → r%3=2 → s%3=2 → p ∣ F → r ∣ F → s ∣ F →
      p ≠ r → s ≠ p → s ≠ r → False) :
    ∃! p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ F := by
  obtain ⟨p,hp,hd,hmp⟩ := exists_prime_mod3 F hm
  refine ⟨p,⟨hp,hmp,hd⟩,?_⟩
  rintro r ⟨hr,hmr,hrd⟩
  by_contra hne
  obtain ⟨k,hk⟩ := hd
  have hrk : r ∣ k := by
    rw [hk] at hrd
    exact (hr.dvd_mul.mp hrd).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  obtain ⟨v,hv⟩ := hrk
  have hvm : v%3=2 := by
    rw [hk,hv,Nat.mul_mod p,Nat.mul_mod r,hmp,hmr] at hm
    omega
  obtain ⟨s,hsp,hsd,hms⟩ := exists_prime_mod3 v hvm
  obtain ⟨t,ht⟩ := hsd
  have eqF : F = p*r*s*t := by rw [hk,hv,ht]; ring
  have ds : s ∣ F := ⟨p*r*t,by rw [eqF]; ring⟩
  have sp : s ≠ p := by rintro rfl; exact hsq s hsp hms ⟨r*t,by rw [eqF]; ring⟩
  have sr : s ≠ r := by rintro rfl; exact hsq s hsp hms ⟨p*t,by rw [eqF]; ring⟩
  exact hthree p r s hp hr hsp hmp hmr hms ⟨k,hk⟩ hrd ds (fun eq => hne eq.symm) sp sr

set_option maxRecDepth 5000 in
theorem even_seed {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P, (p+1) = 2^(a+1)*3^13*∏ p ∈ P, p)
    (ha : 8 ∣ a) (hpos : 0 < a) (known : ({11,43,47,53,71} : Finset ℕ) ⊆ P) :
    ∃! p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ 2^a+1 := by
  let D : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let Q := P \ D
  let C : Finset ℕ := {11,47,53,71}
  have hD := core_13 hP E
  have src := strip_core (k := 301535131829910615) (u := 32768) (v := 19683)
    (by decide) hD E (by decide +kernel) (by decide +kernel)
  have qP {p : ℕ} (hp : p ∈ Q) : p ∈ P := Finset.sdiff_subset hp
  have q2 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 := hP p (qP hp)
  have q3 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 3 :=
    ⟨(q2 p hp).1, fun ep => h3 (ep ▸ qP hp)⟩
  have led := limited_threes (k := 9) (by decide) (by decide +kernel) q3 src
  have hK (c : ℕ) (hp : c.Prime) (hd : c ∣ 19683) : c ∈ ({3} : Finset ℕ) := by
    exact prime_dvd_prime_pow (e := 9) Nat.prime_three c hp (by simpa only [show (3:ℕ)^9=19683 by decide] using hd)
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts q2 hK src
  have no2 : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 hpos.ne'; omega
  have prime_ok {p : ℕ} (hm : p%3=2) (hd : p ∣ 2^a+1) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) :=
    ⟨fun e => no2 (e ▸ hd),by simp; omega⟩
  have excluded : ∀ p ∈ C, ¬ p ∣ 2^a+1 := by
    intro p hp
    simp only [C,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Seed13.odd_order_excludes (d := 5) ha (by decide) (by decide) (by decide)
    · exact Seed13.odd_order_excludes (d := 23) ha (by decide) (by decide) (by decide)
    · exact Seed13.odd_order_excludes (d := 13) ha (by decide) (by decide) (by decide)
    · exact Seed13.odd_order_excludes (d := 35) ha (by decide) (by decide) (by decide)
  have csub : C ⊆ Q := by
    intro p hp
    have sub : C ⊆ ({11,43,47,53,71} : Finset ℕ) := by decide
    have dis : Disjoint C D := by decide
    exact Finset.mem_sdiff.mpr ⟨known (sub hp),Finset.disjoint_left.mp dis hp⟩
  have modF : (2^a+1)%3=2 := by
    obtain ⟨k,rfl⟩ := ha
    rw [Nat.add_mod,pow_mul,Nat.pow_mod]
    simp
  apply unique_residue_prime modF
  · intro p pp hm hd
    obtain ⟨h2,h3⟩ := prime_ok hm ((dvd_mul_right p p).trans hd)
    exact square p pp h2 h3 hd
  · intro p r s pp rr ss mp mr ms dp dr ds pr sp sr
    have mem {x : ℕ} (px : x.Prime) (mx : x%3=2) (dx : x ∣ 2^a+1) :=
      seed x px (prime_ok mx dx).1 (prime_ok mx dx).2 dx
    have sub : insert s (insert p (insert r C)) ⊆ Q :=
      insert_subset (mem ss ms ds) (insert_subset (mem pp mp dp) (insert_subset (mem rr mr dr) csub))
    have dvd := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
    rw [prod_insert (show s ∉ insert p (insert r C) by simp [sp,sr,show s ∉ C from fun h => excluded s h ds]),
      prod_insert (show p ∉ insert r C by simp [pr,show p ∉ C from fun h => excluded p h dp]),
      prod_insert (show r ∉ C from fun h => excluded r h dr)] at dvd
    have fixed : 3^7 ∣ ∏ x ∈ C, (x+1) := by decide +kernel
    have h := Nat.mul_dvd_mul (show 3 ∣ s+1 by omega) (Nat.mul_dvd_mul (show 3 ∣ p+1 by omega)
      (Nat.mul_dvd_mul (show 3 ∣ r+1 by omega) fixed))
    exact led (h.trans dvd)

end OMA.WeightCertificates


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
namespace OMA.WeightCertificates

set_option maxRecDepth 5000 in
theorem special_seeds {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P, (p+1) = 2^(a+1)*3^13*∏ p ∈ P, p)
    (ha : a % 16 = 8) (known : ({11,43,47,53,71} : Finset ℕ) ⊆ P) :
    (∀ p : ℕ, p.Prime → p%3 = 2 → p ∣ 2^a+1 → p=257) ∧
    (∃! r : ℕ, r ∈ P ∧ r%3=2 ∧ r ∉ ({5,11,17,47,53,71,257,617} : Finset ℕ)) := by
  let D : Finset ℕ := {5,7,11,13,17,19,43,103,257,617,398581}
  let Q := P \ D
  have base := core_13 hP E
  have h257 : 257 ∣ 2^a+1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha
    norm_num [Nat.add_comm 1] at h
    exact h
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_,source,_,_,_,_,_,_⟩ := facts hP hK E
  have g257 : 257 ∈ P := source 257 (by norm_num) (by decide) (by decide) h257
  have hD : D ⊆ P := by
    intro p hp
    have sub : D ⊆ ({5,7,13,17,19,103,617,398581} : Finset ℕ) ∪
        ({11,43,47,53,71} : Finset ℕ) ∪ {257} := by decide
    rcases Finset.mem_union.mp (sub hp) with h | h
    · exact (Finset.mem_union.mp h).elim (fun h => base h) (fun h => known h)
    · have ep : p=257 := Finset.mem_singleton.mp h
      simpa only [ep] using g257
  have strip := strip_core (k := 1283635056199929488055) (u := 1048576) (v := 562059)
    (by decide) hD E (by decide +kernel) (by decide +kernel)
  have qP {p : ℕ} (hp : p ∈ Q) : p ∈ P := Finset.sdiff_subset hp
  have q3 (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 3 :=
    ⟨(hP p (qP hp)).1, fun e => h3 (e ▸ qP hp)⟩
  have ha8 : 8 ∣ a := by omega
  have bud := Seed13.exact_three_budget ha8 q3 strip
  have hc : ({47,53,71} : Finset ℕ) ⊆ Q := by
    intro p hp
    have sub : ({47,53,71} : Finset ℕ) ⊆ {11,43,47,53,71} := by decide
    have dis : Disjoint ({47,53,71} : Finset ℕ) D := by decide
    exact Finset.mem_sdiff.mpr ⟨known (sub hp), Finset.disjoint_left.mp dis hp⟩
  constructor
  · obtain ⟨p,_,uniq⟩ := even_seed hP h3 E ha8 (by omega) known
    have ep := uniq 257 ⟨by norm_num,by decide,h257⟩
    exact fun q hq hm hd => (uniq q ⟨hq,hm,hd⟩).trans ep.symm
  · have equiv (r : ℕ) : (r ∈ Q \ ({47,53,71} : Finset ℕ) ∧ r%3=2) ↔
        (r ∈ P ∧ r%3=2 ∧ r ∉ ({5,11,17,47,53,71,257,617} : Finset ℕ)) := by
      have eqs : (D ∪ ({47,53,71} : Finset ℕ)).filter (fun x => x%3=2) =
          ({5,11,17,47,53,71,257,617} : Finset ℕ) := by decide
      constructor
      · rintro ⟨hr,hm⟩
        obtain ⟨hQ,hC⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨hp,hD⟩ := Finset.mem_sdiff.mp hQ
        refine ⟨hp,hm,?_⟩
        intro hx
        rw [← eqs] at hx
        exact (Finset.mem_union.mp (Finset.mem_filter.mp hx).1).elim hD hC
      · rintro ⟨hp,hm,out⟩
        have hn : r ∉ D ∪ ({47,53,71} : Finset ℕ) := by
          intro h
          apply out
          rw [← eqs]
          exact Finset.mem_filter.mpr ⟨h,hm⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,fun h => hn (Finset.mem_union_left _ h)⟩,
          fun h => hn (Finset.mem_union_right _ h)⟩,hm⟩
    obtain ⟨r,hr,hu⟩ := Seed13.last_residue bud hc
    exact ⟨r,(equiv r).mp hr,fun q hq => hu q ((equiv q).mpr hq)⟩

end OMA.WeightCertificates


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
open OMA.WeightCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

-- H1 covers numbers divisible by at least one of 23 and 31.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 11 ∨ n.factorization 3 = 13 ∨ n.factorization 3 = 19) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 11 → ∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 13 → ∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.factorization 3 = 19 → ∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    262 ≤ padicValNat 2 n →
    (23 ∣ n ∨ 31 ∣ n) →
    (n.factorization 3 = 11 → 5 ∣ n ∧ 11 ∣ n) →
    (n.factorization 3 = 19 → 23 ∣ n ∧ 31 ∣ n) →
    padicValNat 2 n ≤ A

-- H2 covers the remaining exponent-thirteen branch with its five forced primes.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2,4,16} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    262 ≤ padicValNat 2 n →
    ¬23 ∣ n → ¬31 ∣ n →
    (∀ p ∈ ({11,43,47,53,71} : Finset ℕ), p ∣ n) →
    (Even (padicValNat 2 n) →
      ∃! p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ 2^padicValNat 2 n+1) →
    (padicValNat 2 n % 16 = 8 →
      (∀ p : ℕ, p.Prime → p%3=2 → p ∣ 2^padicValNat 2 n+1 → p=257) ∧
      (∃! r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ r%3=2 ∧ r ∉ ({5,11,17,47,53,71,257,617} : Finset ℕ))) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 5000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ⟨A₁,B₁⟩ ⟨A₂,B₂⟩
  refine ⟨max 262 (max A₁ A₂), ?_⟩
  intro n hu sole es sieve sieve₁₁ sieve₁₃ sieve₁₉
  by_cases ha : 262 ≤ padicValNat 2 n
  · have hn := hu.2.ne'
    have hpos : n.factorization 3 ≠ 0 := by rcases es with h|h|h <;> omega
    have hp3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos hpos,hn⟩
    have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p=1 := by
      intro p hp h2 h3
      have prime := Nat.prime_of_mem_primeFactors hp
      have positive := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      have one : ¬ 2 ≤ n.factorization p := fun h =>
        h3 ((sole p).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
      omega
    obtain ⟨hP,E⟩ := kernel_balance_one hu hp3 (by decide) simple
    rw [Nat.factorization_def n Nat.prime_two] at E
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
    have h3 : 3 ∉ P := fun h => (Finset.mem_filter.mp h).2 (by decide)
    have dvdN {p : ℕ} (hp : p ∈ P) : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
    have toP {p : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h : p ∣ n) : p ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pp,h,hn⟩⟩,
        fun hp => h3 (Finset.mem_singleton.mp hp)⟩
    have c11 (h : n.factorization 3=11) : 5 ∣ n ∧ 11 ∣ n ∧ (23 ∣ n ∨ 31 ∣ n) := by
      rw [h] at E
      obtain ⟨a,b,c⟩ := classify11 hP h3 E ha
      exact ⟨dvdN a,dvdN b,c.imp dvdN dvdN⟩
    have c19 (h : n.factorization 3=19) : 23 ∣ n ∧ 31 ∣ n := by
      rw [h] at E
      have H := core_19 hP E
      exact ⟨dvdN (H (by decide : 23 ∈ ({23,31} : Finset ℕ))),dvdN (H (by decide : 31 ∈ ({23,31} : Finset ℕ)))⟩
    by_cases small : 23 ∣ n ∨ 31 ∣ n
    · exact (B₁ n hu sole es sieve sieve₁₁ sieve₁₃ sieve₁₉ ha small
        (fun h => ⟨(c11 h).1,(c11 h).2.1⟩) c19).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h23 : ¬23 ∣ n := fun h => small (Or.inl h)
      have h31 : ¬31 ∣ n := fun h => small (Or.inr h)
      have he : n.factorization 3=13 := by
        rcases es with h|h|h
        · exact (small (c11 h).2.2).elim
        · exact h
        · exact (h23 (c19 h).1).elim
      rw [he] at E
      have known := classify13 hP h3 E ha (fun h => h23 (dvdN h)) (fun h => h31 (dvdN h))
      refine le_trans ?_ ((le_max_right A₁ A₂).trans (le_max_right 262 _))
      apply B₂ n hu sole he sieve (sieve₁₃ he) ha h23 h31 (fun p hp => dvdN (known hp))
      · intro even
        have h2 := sieve₁₃ he 2 (by decide)
        have h4 := sieve₁₃ he 4 (by decide)
        obtain ⟨k,hk⟩ := even
        have ha8 : 8 ∣ padicValNat 2 n := by omega
        exact even_seed hP h3 E ha8 (by omega) known
      · intro ha16
        obtain ⟨seed,⟨r,hr,unique⟩⟩ := special_seeds hP h3 E ha16 known
        refine ⟨seed,r,⟨(hP r hr.1).1,(hP r hr.1).2,dvdN hr.1,hr.2⟩,?_⟩
        rintro q ⟨pp,h2,hd,hm,out⟩
        exact unique q ⟨toP pp h2 (by omega) hd,hm,out⟩
  · exact (Nat.le_of_lt (by omega : padicValNat 2 n < 262)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
