import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2

Direct proof of hypothesis `H2` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1`
(unitary perfect numbers `n = 2 ^ a * 3 ^ 5 * ∏_{p ∈ P} p` with `a` even and `16 ∤ a`): proves `a ≤ 63`
(vacuous for `262 ≤ a`), closing all three 2-adic classes `a % 4 = 2`, `a % 8 = 4`, and `a % 16 = 8`.

Credit: @drdedge. Uses the base graph/weight lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`,
`kernel_balance_one`, `two_pow_add_one_dvd_of_odd_mul`, ...) from @adammcarter's ancestor reductions and
adapts @aroth01's kernel-checked frontier-tree architecture to core `3 ^ 5` across all three Fermat roots
`r0 ∈ {5, 17, 257}` with `subProdsLE` pruning and compact window-branch constructors.
-/

namespace OMA.P_Erdos1052_z3_e5_even

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- Section 1. Computable frontier checks.

def subProdsLE (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let s := subProdsLE N t
    s ++ (s.filter (fun d => Nat.ble (c * d) N)).map (fun d => c * d)

def opens (r0 : ℕ) (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != r0 && c != 61 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89, 97]

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v || X.any (v == ·) || Y.any (v == ·) ||
    (smallPrimes ++ F).any (fun f => Nat.blt 1 f && Nat.blt f v && v % f == 0)

def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 6 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 6 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 6 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 6 == 0 then 3
  else if (3 ^ 5 * succProd X) % 3 ^ 6 == 0 then 4
  else 5

def winOk (r0 : ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Nat.blt N' (2 * N) &&
    let jr := List.range (ledgerLeft X + 1)
    (subProdsLE N (opens r0 X)).all (fun d => jr.all (fun j =>
      Nat.blt N (3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 244 * succProd X)

def lowOk (r0 : ℕ) (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens r0 X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens r0 X).length + ledgerLeft X) * (N - 3))

-- Section 2. Context and search state.

structure Ctx (P : Finset ℕ) (m r0 : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hr0 : ∀ p ∈ P, ¬ r0 ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLE (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ≤ N → d ∣ l.prod →
    d ∈ subProdsLE N l
  | [], _, d, _, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hdN, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLE
    dsimp only
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨d', List.mem_filter.mpr
        ⟨mem_subProdsLE N t ht d' hd'N (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), Nat.ble_eq.mpr hdN⟩, rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLE N t ht d hdN (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {r0 : ℕ} {X : List ℕ} {c : ℕ} (hc : c ∈ X) (hr0 : c ≠ r0) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens r0 X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨hr0, h61⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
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

-- Section 4. Window extension lemma.

theorem extend {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk r0 X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  dsimp only [winOk] at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens r0 X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hr0 p hp (e ▸ hcp)) (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens r0 X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < ledgerLeft X + 1 := by
    unfold ledgerLeft
    by_contra hj
    have h2 : 3 ^ 6 ∣ 3 ^ j * succProd X := by
      split_ifs at hj with h1 h2 h3 h4 h5
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
      · exact pow_mul_dvd (by omega : 6 ≤ j) (Dvd.intro _ rfl)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    have hpodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | h2
      · exact absurd h2 hp2
      · exact h2
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.pow_pos (n := j) (by norm_num))) hwN
  have hmem : d ∈ subProdsLE N (opens r0 X) := mem_subProdsLE N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdN hdD
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact absurd (Nat.blt_eq ▸ h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX hx
    · exact hY p hy hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. Upper and lower contradictions.

theorem up_kill {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) {X Y : List ℕ} {N : ℕ}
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
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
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

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk r0 X N = true) : False := by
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
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens r0 X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hr0 q hqP (e ▸ (hg q).1)) (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens r0 X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens r0 X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens r0 X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens r0 X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens r0 X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens r0 X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens r0 X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees and soundness.

inductive T where
  | U : T
  | L : T
  | D : T → T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T
  | M : ℕ → T → T → T

open T

def chk (r0 : ℕ) : T → List ℕ → List ℕ → ℕ → Bool
  | U, X, _, _ => upOk X
  | L, X, _, N => lowOk r0 X N
  | D t, X, Y, N => winOk r0 X Y [] N (2 * N - 1) && chk r0 t X Y (2 * N - 1)
  | W N' F t, X, Y, N => winOk r0 X Y F N N' && chk r0 t X Y N'
  | B y t1 t2, X, Y, N => decide (y ∉ X) && chk r0 t1 (y :: X) Y N && chk r0 t2 X (y :: Y) N
  | M y t1 t2, X, Y, N =>
      winOk r0 X Y [] N y && decide (y ∉ X) && chk r0 t1 (y :: X) Y y && chk r0 t2 X (y :: Y) y

theorem sound {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk r0 t X Y N = true → St P X Y N → False
  | U, _, _, _, h, hs => up_kill C hs h
  | L, _, _, _, h, hs => low_kill C hs h
  | D t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y (2 * N - 1) h.2 (extend C hs h.1)
  | W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)
  | M y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hs' := extend C hs h.1.1.1
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y y h.1.2 (incl hs' hy h.1.1.2)
    · exact sound C t2 X (y :: Y) y h.2 (excl hs' hy)

theorem stepW {m r0 : ℕ} {P : Finset ℕ} (C : Ctx P m r0) {X Y F : List ℕ} {N N' : ℕ}
    (hw : winOk r0 X Y F N N' = true) (ht : St P X Y N' → False) (hs : St P X Y N) : False :=
  ht (extend C hs hw)

theorem branch {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ}
    (hyX : y ∉ X) (h1 : St P (y :: X) Y N → False) (h2 : St P X (y :: Y) N → False)
    (hs : St P X Y N) : False := by
  by_cases hy : y ∈ P
  · exact h1 (incl hs hy hyX)
  · exact h2 (excl hs hy)

-- Section 7. Certificate trees by 2-adic class.

set_option maxRecDepth 200000 in
def c_0 : T :=
  D (M 7 (M 11 (M 13 (M 17 (M 23 (M 43 (M 67 (M 103 (M 127 (D (M 367 (M 733 (M 823 (D (M 2143 (D (M 5503 L L))
  (D L))) (D (M 2143 (D L) (D L)))) (M 823 (D (M 2143 (D L) (D L))) (D (M 2143 (D L) (D L))))) (D (M 823 (M 1471
  (M 2143 L L) (M 2143 L L)) (M 1471 (M 2143 L L) (M 2143 L L)))))) (D (M 367 (M 733 (M 823 (D L) (D L)) (M 823
  (D L) (D L))) (D L)))) (M 127 (D (M 367 (M 733 (M 1117 L L) (M 1117 L L)) (D (M 1117 L L)))) (D (M 367 (D L)
  (D L))))) (M 103 (M 127 (D (M 271 (M 367 (M 541 (M 733 (M 823 (D L) (D L)) (M 823 (D L) (D L))) (M 733 (M 823
  (D L) (D L)) (M 823 (D L) L))) (M 541 (M 823 L L) (M 823 L L))) (M 367 (D L) (D L)))) (D (M 271 (M 367 (M 541
  L L) (M 541 L L)) (M 367 (D L) (D L))))) (M 127 (D (M 271 (M 367 (M 541 (M 733 L L) L) (M 541 L L)) (M 367 (D
  L) (D L)))) (D (M 271 (M 367 L L) (M 367 L L)))))) (M 67 (M 103 (M 127 (D (M 367 (D L) (D L))) (D (M 367 L
  L))) (M 127 (D (M 367 L L)) (D L))) (M 103 (M 127 (D (M 271 (M 367 L L) (M 367 L L))) (D L)) (M 127 (D L) (D
  L))))) (M 43 (M 47 (M 67 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D L))) (M 103 (M 127 (D (M 271
  (D L) (D L))) (D L)) (M 127 (D (M 271 (D L) L)) (D L)))) (M 67 (M 103 (M 127 (M 191 (D L) (M 257 L (M 383 L
  L))) (M 191 (D L) (M 257 L L))) (M 127 (M 191 (D L) (M 257 L L)) (M 191 L L))) (M 101 (M 103 (M 127 (D L) (D
  L)) (M 127 (D L) (D L))) (M 103 (M 127 (M 191 (M 271 L L) (M 257 L L)) (M 191 L L)) (M 127 (M 191 (M 271 L L)
  L) (M 191 L L)))))) (M 47 (M 67 (M 103 (M 127 (D (D L)) (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) (D L))
  (M 127 (D L) (D L)))) (M 67 (M 103 (M 127 (M 131 (D L) (M 191 (D L) L)) (M 131 (D L) (M 191 L L))) (M 127 (M
  131 (D L) (M 191 L L)) (M 131 L L))) (M 101 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M 103 (M 127 (M 131 (D L)
  (M 191 L L)) L) (M 127 (M 131 (D L) (M 191 L L)) L))))))) (M 23 (M 43 (M 47 (D (M 103 (M 127 (M 137 (D L) (M
  191 (M 367 L L) (M 257 L (M 281 L L)))) (M 137 (D L) (M 191 (M 367 L L) (M 257 L L)))) (M 127 (M 137 (D L) (M
  191 (M 367 L L) (M 257 L L))) (M 137 (D L) (M 191 (M 367 L L) L))))) (M 71 (M 103 (M 127 (D L) (D L)) (M 127
  (D L) (D L))) (M 103 (M 127 (M 137 (M 191 (D L) L) (M 191 (M 257 L L) (M 257 L L))) (M 137 (M 191 L L) (M 191
  L L))) (M 127 (M 137 (M 191 L L) (M 191 L L)) (M 137 L (M 191 L L)))))) (M 47 (D (M 103 (M 127 (M 131 (D L) (M
  137 (D L) (M 191 (M 367 L L) (M 263 L L)))) (M 131 (D L) (M 137 (D L) (M 191 L L)))) (M 127 (M 131 (D L) (M
  137 (D L) (M 191 L L))) (M 131 L (M 137 L (M 191 L L)))))) (M 71 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M
  103 (M 127 (M 131 (M 137 L (M 191 L L)) (M 137 (M 191 L L) (M 191 L L))) L) (M 127 (M 131 (M 137 L L) (M 137 L
  (M 191 L L))) L))))) (M 43 (M 47 (M 71 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M 103 (M 127 (M 191 L L) (M
  191 L L)) (M 127 (M 191 L L) L))) (M 53 (M 103 L L) (M 71 (M 103 L L) (M 103 (M 107 L L) L)))) (M 47 (M 71 (M
  103 L L) (M 103 (M 127 (M 131 L L) L) L)) (M 53 (M 103 L L) (M 71 (M 103 L L) (M 103 L L))))))) (M 17 (M 23 (M
  43 (M 67 (M 127 (M 223 L L) L) (M 127 (M 223 L L) L)) (M 67 (M 127 L L) (M 127 L L))) (M 41 (M 43 (M 67 (M 127
  L L) (M 127 L L)) (M 67 (M 127 L L) L)) (M 43 (M 47 (M 67 (M 127 L L) (M 127 L L)) (M 67 (M 83 L (M 127 L L))
  (M 83 L L))) (M 47 (M 67 (M 127 L L) (M 127 L L)) (M 67 (M 83 L L) L))))) (M 23 (M 41 (M 43 (M 47 (D (M 127 L
  L)) (D L)) (M 47 (D L) (D L))) (M 43 (M 47 (M 83 (M 127 L L) (M 127 L L)) (M 71 (M 127 L L) (M 83 L L))) (M 47
  (M 83 L L) (M 71 L (M 83 L L))))) (M 41 (M 43 (M 47 (D L) (M 71 L L)) (M 47 (D L) (M 71 L L))) (M 43 (M 47 (M
  71 L (M 83 L L)) (M 53 L (M 71 L L))) (M 47 (M 71 L L) (M 53 L (M 71 L L)))))))) (M 13 (M 17 (M 23 (D (M 47 (M
  67 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M 103 L L)) (M 67 (M 103 L L) (M 101 L L)))) (D (M 47 (M 67 (M 103
  L L) (M 101 L L)) (M 67 (M 71 L L) L)))) (M 23 (D (M 47 (M 71 L (M 103 L L)) (M 53 (M 103 L L) (M 71 L L))))
  (D (M 47 (M 53 L (M 71 L L)) (M 53 L (M 71 L L)))))) (M 17 (M 23 (M 41 (M 67 L L) (M 47 (M 67 L L) (M 67 L
  L))) (M 41 (M 47 L L) (M 47 (M 67 L L) L))) (M 23 (M 41 (M 47 (D L) L) (M 47 (M 71 L L) (M 53 L L))) (M 41 L
  (M 47 L L)))))) (M 11 (M 17 (M 23 (M 43 L L) (M 43 L L)) (M 23 (M 43 L L) (M 43 L L))) (M 17 (M 23 (D L) (D
  L)) (M 23 (D L) (D L)))))
set_option maxHeartbeats 20000000 in
theorem hc_0 : chk 5 c_0 [5,31,61] [3] 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_1 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_1 : chk 17 c_1 [37,23,19,13,11,7,5,17,31,61] [3] 37 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_2 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_2 : chk 17 c_2 [43,23,19,13,11,7,5,17,31,61] [37,3] 43 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_3 : T :=
  M 127 U (M 151 U (D (M 367 (M 607 U (M 733 U (M 823 U (D (D (M 3343 (D (M 8191 (M 11743 (M 13183 (M 16381 (D
  (W 65521 [181] (W 131041 [263] (M 131071 (D (D (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L))
  (D L)))) (D (D (M 524287 (D L) (D L)))))))) (D (D (W 131041 [263] (M 131071 (M 262111 L L) (M 262111 L L))))))
  (M 16381 (D (W 65521 [181] (D L))) (D (D (D L))))) (M 13183 (M 16381 (D (W 65521 [181] (W 131041 [263] L))) (D
  (D (W 131041 [263] L)))) (M 16381 (D (W 65521 [181] (D L))) (D (D L))))) (M 11743 (M 13183 (D (D L)) (D (D
  L))) (M 13183 (D (D L)) (D (D L)))))) (D (M 8191 (M 11743 (M 13183 (M 16381 (D (W 53503 [167,181] (B 53503 L
  L))) (D (W 53503 [167] (B 53503 L L)))) (M 16381 (M 18127 (W 36253 [181] L) (W 36253 [181] L)) (M 18127 (D L)
  (D L)))) (M 13183 (M 16381 (D (W 53503 [167,181] (B 53503 L L))) (D L)) (M 16381 (M 18127 (W 36253 [181] L) (W
  36253 [181] L)) (M 18127 (D L) (D L))))) (M 11743 (M 13183 (D L) (M 18127 (D L) (D L))) (M 13183 (D L) (M
  18127 L L))))))))))) (M 607 (M 823 (M 1213 U (M 1471 U (D (D (M 8191 (M 16381 (M 19423 (W 38845 [181] (D L))
  (W 38845 [181] (M 55843 L L))) (M 19423 (D (D L)) (D L))) (D (M 19423 (D L) (D L)))))))) (M 1213 (M 1471 (D (D
  (M 8191 (M 13183 (M 16381 U (D (W 65521 [103] (W 131041 [263] (M 131071 (W 262111 [139,229] (B 262111 (M
  524221 (M 524287 (W 1048573 [137] L) (W 1048573 [137] L)) (M 524287 (W 1048573 [137] L) (W 1048573 [137] L)))
  (W 524221 [383] (M 524287 (W 1048447 [137] (B 1048447 L L)) (W 1048447 [137] (B 1048447 L L)))))) (W 262111
  [139,229] (B 262111 (D L) (W 524221 [383] L)))))))) (M 16381 (M 18127 U (W 36253 [181] (W 72505 [103] (M
  131071 (W 210943 [139,229] (B 210943 (D L) (M 290047 (M 524287 L L) (M 524287 L L)))) (W 210943 [139,229] (B
  210943 (D L) (M 290047 L L))))))) (M 18127 (D (W 72505 [103] (M 131071 (W 262111 [139] (B 262111 (D L) (D L)))
  (W 262111 [139] (B 262111 L L))))) (D (W 72505 [103] (M 131071 (W 210943 [139,229] (B 210943 L L)) L)))))) (M
  13183 (D (W 52729 [103] (D L))) (M 18127 (D (W 72505 [103] L)) (D (W 72505 [103] L))))))) (D (D (M 8191 (M
  13183 (M 16381 (D L) (D L)) (M 16381 (M 18127 L (W 36253 [181] L)) (M 18127 L L))) (M 13183 (D L) L))))) (M
  1471 (D (D (M 8191 (M 13183 (M 16381 (M 19423 L L) L) (M 16381 L L)) (M 13183 L L)))) (D (D (M 8191 (M 13183 L
  L) L)))))) (M 823 (M 1471 (D (M 3343 (D (M 8191 (D L) (D L))) (D (M 8191 (D L) L)))) (M 1747 (D (D L)) (M 3343
  (D L) (D L)))) (M 1471 (D (M 3343 (D L) (D L))) (M 1747 (D (D L)) (M 3343 L (D L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_3 : chk 17 c_3 [103,23,19,13,11,7,5,17,31,61] [43,37,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_4 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_4 : chk 17 c_4 [151,127,23,19,13,11,7,5,17,31,61] [103,43,37,3] 151 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_5 : T :=
  M 607 U (M 733 U (D (D (M 4567 (M 8191 (M 9133 (M 11743 (M 16381 (D (W 65521 [167,181] (M 73063 (M 131071 (W
  262141 [317] L) L) (M 131071 L L)))) (D (W 65521 [167] (M 73063 (M 131071 L L) L)))) (M 16381 (D (W 65521
  [167,181] L)) (D (W 65521 [167] L)))) (M 11743 (M 16381 (D (W 65521 [167,181] L)) (D (W 65521 [167] L))) (M
  16381 (D (W 65521 [167,181] L)) (D (W 65521 [167] L))))) (M 9133 (M 11743 (D (W 46969 [167] L)) (D (W 46969
  [167] L))) (M 11743 (D (W 46969 [167] L)) (D L)))) (M 8191 (M 11743 (M 16381 (D L) (D L)) (M 16381 (D L) (D
  L))) (M 11743 (D L) (D L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_5 : chk 17 c_5 [571,367,127,23,19,13,11,7,5,17,31,61] [151,103,43,37,3] 571 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_6 : T :=
  M 733 U (M 1213 (M 1663 U (M 2287 U (M 3301 U (D (M 8191 U (M 9151 U (M 11743 U (D (M 36607 U (M 38167 U (M
  64591 U (M 72643 U (M 126151 (M 131071 U (W 262141 [229] (M 372871 (M 524287 (M 745741 U (M 1009207 U (M
  1048573 U (D (W 4194289 [743,877] (D (M 16406323 (M 16777183 (D L) (D L)) (M 16777183 (D L) (W 33554365 [149]
  L))))))))) (M 745741 (M 1009207 (M 2018413 U (W 4036825 [743] (D (D (M 23863711 (W 47727421 [107] (D L)) (W
  47727421 [107,947] (D L))))))) (D (W 4036825 [743] (W 8073649 [877] (D L))))) (M 1009207 (M 2018413 (W 4036825
  [743] (D (D L))) (W 4036825 [743] (D L))) (D (W 4036825 [743] L))))) (M 524287 (M 1009207 (W 1048573 [467] (B
  1048573 (M 2018413 (W 4036825 [743] (M 5722111 (D (W 22888441 [1289,2753] L)) (D (W 22888441 [113,1289] L))))
  (W 4036825 [743] (M 5722111 (D L) (D L)))) (M 2018413 (W 4036825 [743] (M 5722111 (D L) (D L))) (W 4036825
  [743] (M 5722111 L (D L)))))) (W 1048573 [467] (B 1048573 (D (W 4194289 [743,877] (M 5722111 L (D L)))) (D (W
  4194289 [743,877] (M 5722111 L L)))))) (M 1009207 (W 2018413 [467] (B 2018413 (W 4036825 [743] L) (W 4036825
  [743] L))) (W 2018413 [467] (W 4036825 [743] L))))))) (M 131071 (W 152671 [127] (B 152671 U (W 305341
  [139,229] (M 308101 (M 524287 (M 585727 U (W 1048573 [101,467] (B 1048573 U (D (W 4194271 [157,239,431,743] (B
  4194271 (D (W 9771007 [2591] (B 9771007 (M 9859231 U (M 16777183 U (W 33554167 [149] (B 33554167 U (D (D (W
  216903103 [229] (B 216903103 (W 433806205 [137] (W 867612409 [233] (D L))) (W 433806205 [137,691] (W 738197503
  [191,233] (B 738197503 (D L) (M 1476392191 L L)))))))))))) (M 9859231 (W 16777183 [557] (B 16777183 U (W
  33554167 [149] (B 33554167 U (M 37486591 U (M 53740543 U (D (M 109051903 (W 218103805 [229] (W 315495391
  [6691] (B 315495391 (M 384826657 U (W 738197503 [233] (B 738197503 (W 1476395005 [211,547] (M 2147483647 (W
  4294967293 [103] (W 8589934585 [9241,12619] (W 12314476543 [463] (B 12314476543 (W 24628953085 [421] (D L)) (W
  24628953085 [421] (D L)))))) (W 4294967293 [103] (W 8589934585 [12619] (W 12314476543 [463] (B 12314476543 (W
  24628953085 [421] L) (W 24628953085 [421] L))))))) (W 1476392191 [211,547] (B 1476392191 (M 2147483647 (W
  4294967293 [103,2113] (W 8589934585 [9241] (W 12314476543 [463] (B 12314476543 (W 24628953085 [421] L) (W
  24628953085 [421] L))))) (W 4294967293 [103,2113] (D L))) (M 2147483647 (W 4294967293 [103,761,40993] (W
  8589934585 [9241,12619] (W 12314476543 [463] (B 12314476543 L L)))) (W 4294967293 [103,761,40993] (W
  8589934585 [12619] L)))))))) (M 384826657 (W 738197503 [233] (B 738197503 (W 1476395005 [547] (M 2147483647 (D
  (W 8589934585 [9241,18049] (W 17179869169 [421] L))) (D (W 8589934585 [18049] (W 17179869169 [421] L))))) (W
  1476395005 [547] (M 2147483647 (W 4294967293 [40993] (W 8589934585 [9241,18049] L)) (W 4294967293 [40993] (W
  8589934585 [18049] L)))))) (W 738197503 [233] (B 738197503 (W 1476395005 [211,547] (M 2147483647 (W 4294967293
  [103] (W 8589934585 [101,9241,12619,18049] L)) (W 4294967293 [103] L))) (W 1476392191 [211,547] (B 1476392191
  (M 2147483647 (W 4294967293 [103,2113] L) (W 4294967293 [103,2113] L)) (M 2147483647 (W 4294967293
  [103,761,40993] L) (W 4294967293 [103,761,40993] L)))))))))) (W 218103805 [113,229,5387] (W 315495391 [6691]
  (B 315495391 (M 384826657 (M 436204183 (W 738197503 [233] (B 738197503 (D (M 2147483647 (M 3489633463 L L) (M
  3489633463 L L))) (D (M 2147483647 (M 3489633463 L L) L)))) (W 738197503 [233] (B 738197503 (D (W 2147483647
  [229] (B 2147483647 (D L) L))) (D (W 2147483647 [229] (B 2147483647 L L)))))) (M 436204183 (W 738197503 [233]
  (B 738197503 (W 1476395005 [211] (M 2147483647 L L)) (W 1476392191 [211] (B 1476392191 L (M 2147483647 L
  L))))) (W 738197503 [233] (B 738197503 (W 872413567 [211] (B 872413567 (D L) (D L))) (W 872413567 [211] (B
  872413567 (D L) (M 1476392191 L L))))))) (M 384826657 (M 436204183 (W 738197503 [233] (B 738197503 (D L) (D
  L))) (W 738197503 [233] (B 738197503 (D L) (D L)))) (M 436204183 (W 738197503 [233] (B 738197503 (W 1476395005
  [211] L) (W 1476392191 [211] (B 1476392191 L L)))) (W 738197503 [233] (B 738197503 (W 872413567 [211] (B
  872413567 (D L) (D L))) (W 872413567 [211] (B 872413567 (D L) (M 1476392191 L L)))))))))))))))))) (W 16777183
  [557] (B 16777183 (W 33554167 [257] (B 33554167 (M 37486591 (M 74973181 U (D (W 299892721 [6053] (M 299892727
  U (W 599785453 [233] (W 1073733343 [191,211] (B 1073733343 U (D (M 2147483647 U (M 2523963391 U (W 5047926781
  [127] (D (M 10095853567 U (M 12314476543 (W 24628953085 [74797] (W 49257906169 [353,33773] (D (W 197031624673
  [223] (W 394063249345 [61] (W 788126498689 [709] (D L))))))) (W 24628758577 [74797] (B 24628758577 (W
  49257517153 [353,33773] (D (W 197030068609 [223] (W 394060137217 [61] L)))) (W 49257517153 [353,2143,33773] (W
  57893410303 [163] (B 57893410303 (D (W 231573641209 [223] L)) (M 98515034311 (W 197030068621 [223] L) (W
  197030068621 [223] L))))))))))))))))))))) (M 53740543 (D (D (D (W 859848673 [191,233] (M 1073733343 (D L) (D
  L)))))) (D (M 109051903 (M 216903103 (D (W 867612409 [211,233] (W 1073733343 [547] (B 1073733343 (D L) (D
  L))))) (W 433806205 [6053,6691] (W 738196051 [191,233] (B 738196051 (W 1073733343 [211,547] (B 1073733343 L
  L)) (M 738197503 (W 1073733343 [211,547] (B 1073733343 L L)) (W 1073733343 [211,547] (B 1073733343 L L)))))))
  (W 216903103 [113,5387] (B 216903103 (D (W 867612409 [211,233] L)) (W 433806205 [6053,6691] (W 704935087
  [191,233] (B 704935087 L L))))))))) (M 37486591 (M 74973181 (W 149946361 [229] (W 299892721 [6053] (W
  599785441 [233] (W 1199570881 [191,211] L)))) (W 149946361 [229] (W 299892721 [6053] (M 299892727 (W 599785453
  [233] L) (W 599785453 [233] L))))) (M 53740543 (D (W 214962169 [229] (D L))) (D (M 109051903 (W 216903103
  [229] (B 216903103 (D L) (W 433806205 [6053,6691] L))) (W 216903103 [113,229,5387] (B 216903103 (D L) (W
  433806205 [6053,6691] L))))))))) (W 33554167 [149,257] (B 33554167 (M 37486591 (M 74973181 (D (W 299892721
  [6053] (M 384826657 L L))) (D (W 299892721 [6053] L))) (M 53740543 (D (D L)) (D (M 109051903 (M 216903103 L L)
  (W 216903103 [113,5387] (B 216903103 L L)))))) (M 37486591 (M 74973181 (W 149946361 [229] (W 299892721 [6053]
  L)) (W 149946361 [229] (W 299892721 [6053] L))) (M 53740543 (D (W 214962169 [229] L)) (D (M 109051903 (W
  216903103 [229] (B 216903103 L L)) (W 216903103 [113,229,5387] (B 216903103 L L)))))))))))))) (W 8388541 [61]
  (W 9771007 [2591] (B 9771007 (M 9859231 (M 16777183 (D (M 67108351 (D (D L)) (W 134216701 [683] (D L)))) (W
  33554365 [149] (M 67108351 (D L) (W 134216701 [683] L)))) (M 16777183 (D (M 67108351 (D L) (W 134216701 [683]
  L))) (W 33554365 [149] (M 67108351 L L)))) (M 9859231 (M 13631383 (M 16777183 (D (D (D L))) (W 33554365 [149]
  (D (D L)))) (W 16777183 [557] (B 16777183 (D (M 37486591 (M 67108351 (M 74973181 (D L) (D L)) (M 74973181 (D
  L) (D L))) (M 53740543 (M 67108351 (D L) (D L)) (M 67108351 (M 109051903 L L) (W 109051903 [683] (B 109051903
  L L)))))) (W 33554365 [149] (M 37486591 (M 67108351 L L) (M 53740543 L (M 67108351 (M 109051903 L L) L)))))))
  (M 13631383 (M 16777183 (D (D L)) (W 33554365 [149] (D L))) (W 16777183 [557] (B 16777183 (W 33554365 [257] (M
  37486591 (M 67108351 L L) (M 53740543 L (M 67108351 L L)))) (W 33554365 [149,257] (M 37486591 (M 67108351 L L)
  (M 53740543 L L)))))))))))))))) (M 585727 (W 1171453 [101] (D (W 4194271 [239] (B 4194271 (D (M 9859231 (D (M
  33554167 (D L) (D L))) (D (M 33554167 (D L) (D L))))) (D (M 9859231 (D (D L)) (D (D L)))))))) (W 1171453
  [101,467] (D (W 4194271 [157,239,431,743] (B 4194271 (D L) (W 8388541 [61] L))))))) (M 372871 (M 504607 (M
  524287 U (M 745741 U (W 1491481 [211] (W 2982961 [743] (M 4194271 (D (M 16147423 (M 16406323 (D L) (D L)) (M
  16406323 (D L) (D L)))) (W 8388541 [61] (M 16147423 L L))))))) (M 524287 (M 585727 U (M 745741 U (M 1048573 U
  (D (W 4194271 [157,257,743,1171] (B 4194271 (D (W 13663231 [557,2591] (B 13663231 (M 16777183 (M 33554167 L L)
  (M 33554167 L L)) (M 16406323 (M 16777183 (M 33554167 L L) (M 33554167 L L)) (M 16777183 (M 33554167 L L) (W
  33554167 [149] (B 33554167 L L))))))) (W 8388541 [61] (W 13631383 [2591] (B 13631383 (M 13663231 (M 16777183
  (D L) L) (M 16406323 L (M 16777183 (D L) L))) (W 13663231 [557] (B 13663231 (M 16777183 (D L) L) (M 16406323 L
  (M 16777183 (D L) (W 33554365 [149] L)))))))))))))) (M 585727 (M 745741 U (D (D (M 4194271 (D (D L)) (D (D
  L)))))) (M 745741 (D (W 2982961 [157,257,743] (W 4194271 [1171] (B 4194271 (D (W 13663231 [2591] (B 13663231 L
  L))) (W 8388541 [61] (W 13631383 [2591] (B 13631383 L L))))))) (D (W 2982961 [157,257,743] (W 4194271 [1171]
  (B 4194271 (D L) (W 8388541 [61] L))))))))) (M 504607 (M 524287 (W 1048573 [211,467] (B 1048573 (D (W 4194271
  [743] (B 4194271 (M 5722111 (D (W 16147423 [2753] (B 16147423 (D (M 33554167 (D (M 129179383 L L)) (D (M
  129179383 L L)))) (D (M 33554167 (D L) (D L)))))) (D (M 16147423 (W 32294845 [113] (M 33554167 (M 46137211 L
  (D L)) (M 46137211 L L))) (W 32294845 [113] (M 33554167 (M 46137211 L L) (M 46137211 L L)))))) (M 5722111 (D
  (W 16147423 [2753] (B 16147423 (D (D L)) (D L)))) (W 11444221 [61] (M 16147423 (W 32294845 [113] L) (W
  32294845 [113] L))))))) (D (W 4194271 [743] (B 4194271 (M 5722111 (D (W 16147423 [2753] (B 16147423 L L))) (D
  (M 16147423 L L))) (M 5722111 (D L) (W 11444221 [61] L))))))) (W 1048573 [211,467] (D (W 4194271 [743] (B
  4194271 (M 5722111 L L) L))))) (M 524287 (M 585727 (M 1048573 (D (M 3561367 (M 4194271 (M 7122733 (D (W
  28490929 [113] (M 33554167 (W 67108333 [1993] L) (W 67108333 [1993] L)))) (D (W 28490929 [113] (M 33554167 (D
  L) L)))) (M 7122733 (D (W 28490929 [113] L)) (D (W 28490929 [113] L)))) (M 4194271 (D (M 14245471 (W 28490941
  [113] L) (W 28490941 [113,2971] L))) (D (M 14245471 (W 28490941 [113] L) (W 28490941 [113,2971] L)))))) (D (M
  3561367 (M 4194271 (M 7122733 (D L) (D L)) (M 7122733 (D L) (D L))) (M 4194271 (D (M 14245471 L L)) (D (M
  14245471 L L)))))) (W 1048573 [467,887] (B 1048573 (M 1162303 (D (M 3561367 (M 4194271 (M 7122733 (W 14245465
  [643] L) (W 14245465 [643] L)) (M 7122733 (W 14245465 [643] L) (W 14245465 [643] L))) (M 4194271 (D (W
  14245471 [643] (B 14245471 L L))) (D L)))) (D (W 3561367 [157,257,431,743,1069,1171] (B 3561367 (M 4194271 (M
  5722111 (M 7122733 (W 14245465 [2753] L) (W 14245465 [2753] L)) (M 7122733 (W 14245465 [2591] L) (W 14245465
  [2591] L))) (M 5722111 (M 7122733 L L) (W 7122733 [61] (B 7122733 (W 13631383 [2591] (B 13631383 L L)) L))))
  (M 4194271 (M 5722111 (M 9771007 L L) (W 9771007 [2591] (B 9771007 L L))) (M 5722111 (M 9771007 L L) (W
  9771007 [61,2591] (B 9771007 L L)))))))) (M 1162303 (D (M 3561367 (M 4194271 (M 7122733 L L) (M 7122733 L L))
  (M 4194271 (D L) (D L)))) (D (W 3561367 [157,257,431,743,1069,1171] (B 3561367 (M 4194271 (M 5722111 L L) (M
  5722111 L L)) (M 4194271 (M 5722111 L L) (M 5722111 L L))))))))) (M 585727 (D (D (M 3561367 L (M 4194271 L
  L)))) (W 1162303 [467,887] (B 1162303 (D (M 3561367 L L)) (D (W 3561367 [157,257,431,743,1069,1171] (B 3561367
  L L))))))))))))) (W 152671 [127] (B 152671 (W 305341 [139,229] (M 308101 (M 524287 (W 1048573 [101] (B 1048573
  (D (W 4194289 [239,743] (W 8388577 [101] (M 9859231 (W 19718461 [2357] (D L)) (W 19718461 [2357] (D L)))))) (D
  (W 4194289 [239,743] (W 8388577 [101] L))))) (W 1048573 [101] (D (W 4194289 [239,743] L)))) (M 524287 (M
  1048573 (D (W 4194289 [743,1171] L)) (D (W 4194289 [743,1171] L))) (D (D L))))) (W 305341 [139,229] (M 308101
  (M 524287 (M 585727 (W 1048573 [101] (B 1048573 (D (W 4194289 [239] L)) (D L))) (W 1048573 [101,467] (B
  1048573 (D L) (D L)))) (M 585727 (W 1171453 [101] (D L)) (W 1171453 [101,467] (D L)))) (M 372871 (M 504607 (M
  524287 (M 745741 (W 1048573 [211] (B 1048573 (D (W 4194289 [743] L)) (D (W 4194289 [743] L)))) (W 1048573
  [211] (B 1048573 (D (W 4194289 [743] L)) (D L)))) (M 745741 (W 1491481 [211] L) (W 1491481 [211] L))) (M
  524287 (M 585727 (M 745741 (M 1048573 (D (D L)) (D (D L))) (M 1048573 (D L) (D L))) (M 745741 (M 1048573 (D (W
  4194289 [157,257,743,1171] L)) (D L)) (M 1048573 (D L) (D L)))) (M 585727 (M 745741 (D L) (D L)) (M 745741 (D
  L) (D L))))) (M 504607 (M 524287 (W 1048573 [211,467] (B 1048573 (D L) (D L))) (W 1048573 [211,467] (D L))) (M
  524287 (M 585727 (M 1048573 (D L) (D L)) (W 1048573 [467,887] (B 1048573 (M 1162303 (D L) (D L)) (M 1162303 L
  (D L))))) (M 585727 (D L) (W 1162303 [467,887] (B 1162303 L L)))))))))))))))))))))))) (M 1663 (D (D (M 8191 (M
  11743 (M 16381 U (M 19423 U (D (D (M 131071 (W 262111 [229] (B 262111 (W 427327 [487] (B 427327 (M 524221 (M
  524287 (W 1048573 [757] (B 1048573 (M 1689607 L (D L)) (M 1689607 L L))) (W 1048573 [757] (M 1689607 L L))) (M
  524287 (W 1048573 [757] (B 1048573 (M 1689607 L L) (M 1689607 L L))) (W 1048573 [757] (M 1689607 L L)))) (M
  524221 (M 524287 (W 1048573 [149] (B 1048573 (M 1170751 (D L) (M 1689607 L L)) (M 1170751 (D L) (M 1689607 L
  L)))) (W 1048573 [149] (M 1170751 L L))) (M 524287 (W 1048573 [149] (B 1048573 (M 1170751 (D L) (M 1689607 L
  L)) (M 1170751 (D L) (M 1689607 L L)))) (W 1048573 [149] L))))) (W 427327 [383,487] (B 427327 (M 524287 (W
  1048447 [757] (B 1048447 (M 1048573 (M 1689607 L L) (M 1689607 L L)) (M 1048573 (M 1689607 L L) (M 1689607 L
  L)))) (W 1048447 [757] (B 1048447 L L))) (M 524287 (W 1048447 [149] (B 1048447 (M 1048573 (M 1170751 L L) (M
  1170751 L L)) L)) (W 1048447 [149] (B 1048447 L L))))))) (W 262111 [229] (B 262111 (W 427327 [487] (B 427327
  (M 524221 (M 524287 (W 1048573 [757] L) (W 1048573 [757] L)) (M 524287 (W 1048573 [757] L) (W 1048573 [757]
  L))) (M 524221 (M 524287 (W 1048573 [149] L) (W 1048573 [149] L)) (M 524287 (W 1048573 [149] L) (W 1048573
  [149] L))))) (W 427327 [383,487] (B 427327 (M 524287 (W 1048447 [757] (B 1048447 L L)) (W 1048447 [757] (B
  1048447 L L))) (M 524287 (W 1048447 [149] (B 1048447 L L)) (W 1048447 [149] (B 1048447 L L)))))))))))) (M
  16381 (M 19423 (W 38845 [181] (M 64591 U (D (M 131071 U (M 155383 U (W 310765 [229,487] (M 372871 U (M 524287
  U (M 720763 (D (M 1689607 U (D (M 3405823 U (W 6758431 [173] (B 6758431 U (D (W 27033721 [113,3803] (W
  54067441 [2693] (M 54493183 (D (D (M 315740287 L L))) (M 64600897 (D (D L)) (D (D L))))))))))))) (W 1170751
  [467] (B 1170751 (W 2341501 [233] (W 4683001 [113] (W 9366001 [173] (W 18732001 [113,251] (W 33548287 [3803]
  (B 33548287 L L)))))) (M 1689607 (W 3379213 [233,743] (W 6758425 [251] (W 13516849 [251] (W 27033697 [113]
  L)))) (W 3379213 [233,743] (M 3405823 (W 5722111 [113,173] (B 5722111 (D (W 22888441 [251,2753] L)) (D (W
  22888441 [113,251,3803] L)))) (W 5722111 [113,173] (B 5722111 (D L) (M 6758431 (W 13516861 [251] L) (W
  13516861 [251] L)))))))))))))))))) (W 38845 [181] (M 64591 (D (M 131071 (D (M 516727 (M 524287 (W 1048573
  [149,311] L) (W 1048573 [149,311] L)) (M 524287 (W 1048573 [149] L) (W 1048573 [149] L)))) (D (M 516727 L
  L)))) (D (M 131071 (W 262141 [229] (W 372871 [487] (B 372871 (M 427327 L L) (M 427327 L L)))) (W 262141 [229]
  (W 372871 [487] (B 372871 L L)))))))) (M 19423 (D (M 64591 (D (M 131071 (M 155383 (M 262111 (M 516727 (M
  524221 (M 524287 (W 1048573 [311] L) (W 1048573 [311] L)) (M 524287 (W 1048573 [311] L) (W 1048573 [311] L)))
  (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (M 516727 L L)) (M 262111 (M 516727 L L) (M 516727 L
  L))) (M 155383 (M 262111 (M 516727 L L) (M 516727 L L)) (M 262111 (M 516727 L L) (M 516727 L L))))) (D (M
  131071 (M 155383 (W 262111 [229] (B 262111 (W 372871 [487] (B 372871 (M 524221 L L) (M 524221 L L))) (W 372871
  [383,487] (B 372871 L L)))) (W 262111 [229] (B 262111 (W 372871 [487] (B 372871 L L)) (W 372871 [383,487] (B
  372871 L L))))) (M 155383 (W 262111 [229] (B 262111 (W 372871 [487] (B 372871 L L)) (W 372871 [383,487] (B
  372871 L L)))) (W 262111 [229] (B 262111 (W 372871 [487] (B 372871 L L)) L))))))) (D (M 64591 (D (M 131071 (M
  262111 L L) (M 262111 L L))) (D (M 131071 (W 262111 [229] (B 262111 L L)) (W 262111 [229] (B 262111 L
  L))))))))) (M 11743 (M 19423 (D (D (M 131071 (M 155383 (W 310765 [229,487] L) (W 310765 [229,487] L)) (M
  155383 L L)))) (D (D (M 131071 L L)))) (M 19423 (D (M 64591 (D L) (D L))) (D (M 64591 L L))))))) (M 2287 (D (M
  8191 (M 11743 (M 16381 (M 19423 (W 38845 [181] (D (M 131071 (M 155383 (D L) (D L)) (M 155383 (D L) (D L)))))
  (W 38845 [181] (D (M 131071 L L)))) (M 19423 (D (D (M 131071 L L))) (D (D L)))) (M 16381 (M 19423 (W 38845
  [181] (D (M 131071 L L))) (W 38845 [181] (D L))) (M 19423 (D (D L)) (D (D L))))) (M 11743 (M 19423 (D (D L))
  (D L)) (M 19423 (D L) (D L))))) (M 3301 (D (M 8191 (M 11743 (M 16381 (M 19423 (M 26407 (W 52813 [181] (B 52813
  (D L) (D L))) (W 52813 [181] (D L))) (M 26407 (W 52813 [181] (B 52813 (D L) (D L))) (W 52813 [181] L))) (M
  19423 (M 26407 (M 52813 (D L) (D L)) (D L)) (M 26407 (D L) (D L)))) (M 16381 (M 19423 (M 26407 (W 52813 [181]
  (B 52813 (M 64591 L L) (M 64591 L L))) (W 52813 [181] L)) (M 26407 (W 52813 [181] L) (W 52813 [181] L))) (M
  19423 (M 26407 (D L) (D L)) (M 26407 (D L) (D L))))) (M 11743 (M 19423 (M 26407 (D L) (D L)) (M 26407 (D L) (D
  L))) (M 19423 (M 26407 (D L) L) (M 26407 L L))))) (D (M 8191 (M 9151 (M 11743 (M 16381 (M 18301 (M 19423 (W
  38845 [181] (D L)) (W 38845 [181] L)) (M 19423 (W 38845 [181] L) (W 38845 [181] L))) (M 18301 (M 19423 (D L)
  (D L)) (M 19423 (D L) (D L)))) (M 16381 (M 18301 (M 19423 (W 38845 [181] L) (W 38845 [181] L)) (M 19423 (W
  38845 [181] L) (W 38845 [181] L))) (M 18301 (M 19423 (D L) (D L)) (M 19423 (D L) (D L))))) (M 11743 (M 16381
  (M 19423 (W 36607 [181] (B 36607 L L)) (W 36607 [181] (B 36607 L L))) (M 19423 (M 36607 L L) (M 36607 L L)))
  (M 16381 (M 19423 (W 36607 [181] (B 36607 L L)) (W 36607 [181] (B 36607 L L))) (M 19423 (M 36607 L L) (M 36607
  L L))))) (M 9151 (M 11743 (M 18301 (M 19423 (D L) (D L)) (M 19423 (D L) L)) (M 18301 L L)) (M 11743 (M 19423
  (M 36607 L L) L) (M 19423 L L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_6 : chk 17 c_6 [607,367,127,23,19,13,11,7,5,17,31,61] [571,151,103,43,37,3] 607 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_7 : T :=
  M 733 (D (M 1663 (D (M 3343 (D (M 8191 (M 16381 (D (W 65521 [181] (D (M 131071 (D (D (M 524287 (M 744727 L L)
  (M 744727 L L)))) (D (D L)))))) (D (D (D (M 131071 (M 262111 L L) (M 262111 L L)))))) (D (D (D L))))) (D (M
  8191 (M 16381 (M 32251 (W 64501 [167,181] L) (W 53503 [167,181] (B 53503 L L))) (M 32251 (W 64501 [167] L) (W
  53503 [167] (B 53503 L L)))) (D (M 32251 L L)))))) (M 2287 (D (M 8191 (M 16381 (D L) (D L)) (D (D L)))) (M
  3301 (M 3343 (D (M 8191 (M 16381 (M 26407 (W 52813 [181] L) (W 52813 [181] L)) (M 26407 (D L) (D L))) (D (M
  26407 L L)))) (D (M 8191 (M 16381 (M 26407 L L) (M 26407 L L)) (D L)))) (M 3343 (D (M 8191 (M 16381 (D L) (D
  L)) (D L))) (D (M 8191 (M 9151 (M 16381 (M 18301 L L) L) (M 10867 (M 16381 L L) (M 16381 (M 32251 L L) L))) (M
  9151 (D L) (M 10867 L (D L)))))))))) (D (M 1663 (D (M 3343 (D (M 8191 (M 11743 L L) L)) (D (M 8191 (M 11743 L
  L) L)))) (M 2287 (D (M 8191 L L)) (M 3301 (M 3343 (D L) (D L)) (M 3343 (D L) (D L))))))
set_option maxHeartbeats 20000000 in
theorem hc_7 : chk 17 c_7 [367,127,23,19,13,11,7,5,17,31,61] [607,571,151,103,43,37,3] 607 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_8 : T :=
  M 571 (M 607 (M 1213 (M 1471 (D (M 4567 (M 8191 U (M 9133 U (D (D (W 73057 [103] (M 131071 (W 262141 [139] L)
  (W 262141 [139] L))))))) (M 8191 (M 16381 (D (W 65521 [103,181] (D L))) (D (W 65521 [103] (D L)))) (D (D (W
  65521 [103] L)))))) (D (M 4567 (M 8191 (M 9133 (M 16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 9133 (D (D L))
  (D L))) (M 8191 (D L) (D L))))) (M 1471 (D (M 4567 (M 8191 (M 9133 (M 16381 (M 19423 (W 38845 [181] L) (W
  38845 [181] L)) (M 19423 (D L) (D L))) (M 16381 (M 19423 (W 38845 [181] L) L) (M 19423 L L))) (M 9133 (D L) (D
  L))) (M 8191 (D L) (D L)))) (D (M 4567 (M 8191 (M 9133 (M 16381 L L) (M 16381 L L)) L) (M 8191 (D L) L))))) (D
  (M 1471 (D (M 4567 (M 8191 L L) L)) (M 1747 (D L) (D L))))) (M 607 (M 1213 (M 1471 (M 1663 (D (D (M 8191 (D L)
  (D L)))) (M 2287 (D (M 8191 (D L) L)) (M 3301 (D (M 8191 (D L) L)) (D (M 8191 (M 9151 L L) L))))) (M 1663 (D
  (D L)) (M 2287 (D (M 8191 L L)) (M 3301 (D L) (M 4783 L (M 6577 L L)))))) (M 1471 (M 1663 (D (D L)) (M 2287 (D
  (M 8191 L L)) (M 3301 (D L) (D L)))) (M 1663 (D (D L)) (M 2287 (D L) (M 3301 (D L) (M 4783 L L)))))) (D (M
  1471 (M 1663 (D (M 3343 L (D L))) (M 2287 (D L) (M 3301 L L))) (M 1663 (M 1747 (D L) (M 3343 L L)) (M 1747 (M
  2287 (D L) (M 3301 L L)) (M 2287 (D L) (M 3301 L L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_8 : chk 17 c_8 [127,23,19,13,11,7,5,17,31,61] [367,151,103,43,37,3] 367 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_9 : T :=
  M 151 (D (M 367 (M 571 (M 733 (D (D (M 4567 (M 4831 (M 8191 (M 9133 U (M 9661 U (M 16381 (D (W 65521 [181] (D
  (M 131071 U (M 154591 U (D (M 524287 (M 1048573 (W 2097145 [233,1103] (D (D (D (W 33548287 [853] (B 33548287 L
  L)))))) (W 2097145 [233,1103] (D (D L)))) (D (W 2097145 [233,1103] (D L)))))))))) (D (D (D (M 131071 (M 154591
  (M 262111 (D L) (D L)) (M 262111 (D L) L)) (M 154591 (M 262111 L L) (M 262111 L L))))))))) (M 9133 (M 9661 U
  (D (D (M 73063 (M 131071 (M 154591 (D L) (D L)) (M 154591 (D L) (D L))) (M 131071 (M 154591 (D L) (D L))
  L))))) (M 9661 (D (W 38641 [139] (D (M 131071 (D L) L)))) (D (D (D L)))))) (M 8191 (M 9133 (M 16381 (D (W
  65521 [181] (M 73063 (M 131071 (D L) (D L)) (M 131071 (D L) L)))) (D (D (M 73063 (M 131071 L L) (M 131071 L
  L))))) (M 16381 (D (W 65521 [181] L)) (D (D L)))) (M 9133 (D (D L)) (D (D L))))) (M 4831 (M 8191 (M 9661 (M
  16381 (W 32761 [139] (W 65521 [181] (D L))) (W 32761 [139] (D (D L)))) (M 16381 (D (W 65521 [181] L)) (D (D
  L)))) (M 9661 (D (W 38641 [139] L)) (D (D L)))) (M 8191 (M 16381 (D L) (D L)) (D L)))))) (D (D (M 4567 (M 4831
  (M 8191 (M 9133 L L) L) (M 8191 L L)) (M 4831 (M 8191 L L) (M 8191 L L)))))) (M 733 (D (M 1663 (D (M 4831 (M
  8191 (M 9661 (M 16381 L L) (M 16381 L L)) L) (M 8191 (D L) L))) (M 2287 (D (M 4831 (M 8191 L L) (M 8191 L L)))
  (D (M 4831 (M 8191 L L) (M 8191 L L)))))) (D (M 1663 (D (M 4831 L L)) (M 2287 (D L) (D L)))))) (M 571 (D (M
  1471 (D L) (D L))) (D (M 1471 (M 1663 (D L) (M 2287 L L)) (M 1663 (D L) (M 2287 L L))))))) (D (M 367 (M 571 (M
  607 (M 733 (M 1213 (D L) (D L)) (M 1213 (D L) (D L))) (M 733 (D L) (D L))) (M 607 (M 733 (M 1213 (M 1663 (D L)
  (M 2287 L L)) (M 1663 (D L) L)) (M 1213 (M 1663 L L) (M 1663 L L))) (M 733 (D L) (D L)))) (M 571 (M 607 (D L)
  (D L)) (M 607 (D L) (D L)))))
set_option maxHeartbeats 20000000 in
theorem hc_9 : chk 17 c_9 [23,19,13,11,7,5,17,31,61] [127,103,43,37,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_10 : T :=
  M 47 U (M 73 U (M 103 U (M 127 U (M 191 (D (D (M 1117 U (M 1663 (M 3181 U (M 5503 U (M 8191 (M 16381 U (D (D
  (W 131041 [109] (M 131071 U (W 262111 [131,331] (B 262111 (M 524221 U (M 524287 U (D (M 1270531 U (M 2288287 U
  (M 3405823 (D (W 13623289 [137] (M 19396213 (M 33640447 (M 67280893 (D (D L)) (D (D L))) (D (D (D L)))) (W
  33640447 [137,761,1129] (B 33640447 (M 67280893 (W 134561785 [61] L) (W 134561785 [61] L)) (D (W 90166183 [61]
  (B 90166183 (M 115785727 L L) (M 115785727 L L))))))))) (D (W 13623289 [137] (M 19396213 (M 33640447 L L) (W
  33640447 [137,761,1129] (B 33640447 L L))))))))))) (D (M 524287 (M 1048447 (M 1048573 (M 1270531 U (M 2096893
  U (M 2288287 U (M 3405823 (D (D (W 27246577 [137] (W 33640447 [1129] (B 33640447 (M 67280893 (M 77585077 (D L)
  (W 155170153 [61] L)) (M 77585077 (D L) (W 155170153 [61] L))) (D (M 77585077 (W 155170153 [113] L) (W
  115785727 [61,113,2137] (B 115785727 L (D L)))))))))) (D (D (W 27246577 [137] (W 33640447 [1129] (B 33640447
  (M 54493183 L L) (M 36612607 L (M 54493183 L L))))))))))) (M 1270531 (M 2096893 (M 2541061 U (D (D (W 16777183
  [61] (B 16777183 (D (M 40656991 (W 81313981 [61] (D (D (W 650511841 [139,233] L)))) (W 81313981 [61] (W
  162627961 [157] (D L))))) (D (M 40656991 (W 81313981 [61] (D L)) (W 81313981 [61] (W 162627961 [157]
  L))))))))) (M 2541061 (D (D (M 16777183 (D (D (M 77585077 (W 155170153 [887] L) (W 155170153 [61,887,2137]
  L)))) (D (D (M 77585077 L L)))))) (D (D (W 16777183 [61] (B 16777183 (D L) (D L))))))) (M 2096893 (M 2288287
  (D (W 9153145 [2017] (M 16777183 (W 33554365 [1129] (D L)) (W 33554365 [1129] L)))) (M 3405823 (D (D (M
  16777183 (W 33554365 [137,1129] L) (W 33554365 [137,1129] L)))) (D (D (M 16777183 (W 33554365 [137,1129] L) (W
  33554365 [137,1129] L)))))) (M 2288287 (D (W 9153145 [2017] (M 16777183 L L))) (M 3405823 (D (D (M 16777183 L
  L))) (D (D L))))))) (M 1048573 (M 1270531 (M 2541061 (D (D (W 20328481 [1531] (D (M 45083263 (W 90166525
  [61,887] L) (W 90166525 [61,887] L)))))) (D (D (W 20328481 [61,1531] (D L))))) (M 2288287 (D (W 9153145 [2017]
  (W 18306289 [1531] L))) (M 3405823 (D (D (W 27246577 [137,1531] L))) (D (D L))))) (M 1270531 (M 2541061 (D (D
  (W 16777183 [1531] (B 16777183 L L)))) (D (D L))) (M 2288287 (D (W 9153145 [2017] L)) (M 3405823 (D (D L)) (D
  (D L))))))) (M 1048447 (M 1270531 (M 2096893 (M 2541061 (D (D L)) (D (D L))) (M 2541061 (D (D L)) (D L))) (M
  2096893 (M 2288287 (D (W 9153145 [2017] L)) (M 3405823 (D L) (D L))) (M 2288287 (D L) (M 3405823 (D L) (D
  L))))) (M 1270531 (M 2541061 (D L) (D L)) (M 2288287 (D L) (M 3405823 (D L) L))))))))))))) (D (D (D (W 131041
  [109] L))))))) (M 3181 (M 6361 (M 8191 (M 9931 (M 12721 U (M 16381 U (M 19861 U (D (W 79441 [151] (M 131071 (M
  262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (D L)) (M 262111 (D L) (D L)))))))) (M 12721
  (M 16381 U (D (M 39727 (D (W 131071 [149] (B 131071 (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L)
  (D L))) (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D L) (D L))))) (D (W 131071 [149] (B 131071
  (W 262111 [131,367] (B 262111 (D L) (D L))) (W 262111 [131,367] (B 262111 L L)))))))) (M 16381 (D (W 39727
  [181] (B 39727 (W 79453 [151] (M 131071 (D (D L)) (D L))) (W 79453 [151] (M 131071 (W 262141 [131,367] L) (W
  262141 [131,367] L)))))) (D (M 39727 (W 79453 [151] (M 131071 L L)) (W 79453 [151] (M 131071 L L))))))) (M
  9931 (M 12721 (M 19861 (D (D (W 131071 [149] (B 131071 (D (D (M 524287 (D L) (D L)))) (D (D L)))))) (D (D (W
  131071 [149] (B 131071 (D L) L))))) (M 19861 (D (W 79441 [151] L)) (D (W 79441 [151] L)))) (M 12721 (D (M
  39727 (D L) (D L))) (D (M 39727 L L))))) (M 8191 (M 9931 (M 16381 (M 19861 (M 25447 (W 50893 [181] (B 50893 (D
  (M 131071 (D (D (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (D L)))) (D (D L)))) (D (M
  131071 (D (D L)) (D L))))) (W 50893 [181] (D (W 131071 [137] (B 131071 (D L) L))))) (M 25447 (W 50893 [181] (B
  50893 (D (M 131071 (D L) (D L))) (D (M 131071 (D L) L)))) (W 50893 [181] (D L)))) (M 19861 (M 25447 (M 50893
  (D (M 131071 (M 262111 L L) L)) (D L)) (D (D L))) (M 25447 (M 50893 (D L) (D L)) (D (D L))))) (M 16381 (M
  25447 (W 39727 [181] (B 39727 (M 50893 (D L) (D L)) (M 50893 (D L) (D L)))) (W 39727 [181] (B 39727 (D L) (D
  L)))) (M 25447 (M 39727 (M 50893 L L) (M 50893 (D L) L)) (M 39727 L (D L))))) (M 9931 (M 19861 (M 25447 (D L)
  (D L)) (M 25447 (D L) (D L))) (D (M 25447 (M 39727 L L) L))))) (M 3847 (M 5503 (M 8191 (M 16381 (D (W 65521
  [181] (W 131041 [257] L))) (D (D (W 131041 [257] L)))) (D (D (D L)))) (M 8191 (M 16381 (D (W 65521 [181] L))
  (D (D L))) (D (D L)))) (M 5503 (M 8191 (M 9931 (M 16381 (M 19861 (W 39721 [181] (D L)) (W 39721 [181] (D L)))
  (M 19861 (D (D L)) (D L))) (M 15391 (M 16381 (M 30781 (W 61561 [181] L) (W 61561 [181] L)) (M 30781 (D L) (D
  L))) (M 16381 (D (W 39727 [181] (B 39727 L L))) (D (M 39727 L L))))) (M 9931 (M 19861 (D L) (D L)) (M 15391 (D
  L) (D L)))) (M 8191 (M 9931 (M 16381 (M 19861 (W 39721 [181] L) (W 39721 [181] L)) (M 19861 (D L) (D L))) (M
  15391 (M 16381 (M 30781 L L) (M 30781 L L)) (M 16381 (D L) (D L)))) (M 9931 (D L) (M 15391 L (D L)))))))))))
  (M 257 (D (D (M 1663 (D (M 4111 (M 8191 (M 8221 (M 16381 L L) (M 16381 L L)) L) (M 8191 (D L) L))) (D (M 3847
  (M 4111 (M 8191 L L) (M 8191 L L)) (M 4111 (M 8191 L L) (M 8191 L L))))))) (M 311 (D (D (D (M 3181 (D L) (M
  5503 L L))))) (M 383 (D (M 1117 (M 1531 (M 3061 (M 6121 (M 8191 (M 12241 L L) L) (M 8191 (D L) L)) (D L)) (D
  (D L))) (M 1531 (M 1663 (M 3061 (M 3181 (M 6121 (M 6361 (M 8191 (M 12241 (M 12721 (M 16381 L L) (M 16381 L L))
  L) (M 12241 L L)) (M 8191 (M 12241 L L) L)) (M 6361 (M 8191 (M 12721 L L) L) (M 8191 (D L) L))) (M 5503 (M
  6121 (M 8191 (M 12241 L L) (M 12241 L L)) (M 8191 (D L) L)) (M 6121 (M 8191 (M 12241 L L) L) (M 8191 (D L)
  L)))) (M 3181 (D L) (M 5503 (M 8191 L L) (M 8191 L L)))) (M 3061 (M 3181 (M 6121 L L) (M 3847 (M 5503 L L) (M
  5503 (M 6121 L L) L))) (M 3181 (D L) (M 3847 (M 5503 L L) (M 5503 L L))))) (M 1663 (M 3181 (D L) (M 5503 L L))
  (M 3181 (D L) (M 3847 L L)))))) (M 443 (D (M 1117 (D (D L)) (M 1663 (D L) (D L)))) (D (M 887 (M 1117 (D L) (M
  1663 (D L) (D L))) (M 1031 (M 1663 (D L) (D L)) (M 1117 (D L) (M 1663 (M 2063 L (M 3181 L L)) (M 2063 L
  L))))))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_10 : chk 17 c_10 [43,37,19,13,11,7,5,17,31,61] [23,3] 43 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_11 : T :=
  M 73 U (M 103 U (M 127 (D (D (M 571 U (M 751 U (M 1033 U (M 1627 U (M 1663 U (M 2287 U (M 3301 U (M 3847 U (D
  (M 8191 U (M 9151 U (M 9397 U (M 13441 U (M 15391 U (M 21163 U (M 27823 (M 36607 U (M 72643 U (M 131071 U (W
  262141 [103,127,229] (D (M 524287 (M 585727 (M 1048573 (D (D (W 8388577 [157] L))) (D (D (W 8388577 [157]
  L)))) (W 1048573 [887] (B 1048573 (M 1162303 (D (D L)) (W 2324605 [227] (W 4649209 [157,743,1069] L))) (M
  1162303 (D (D L)) (W 2324605 [227] (W 4649209 [157,743,1069] L)))))) (M 585727 (D (D L)) (W 1162303 [887] (B
  1162303 (D L) (W 2324605 [227] L)))))))))) (M 36607 (M 37591 U (D (M 131071 (D (M 445183 (M 524287 (M 1048573
  (D (W 4194271 [379] (B 4194271 (D L) (D L)))) (D (W 4194271 [379] (B 4194271 (D L) (D L))))) (D (D (W 4194271
  [379] (B 4194271 L L))))) (M 524287 (M 770047 (M 1048573 (W 2097145 [271] (M 4194271 (D L) (D L))) (W 2097145
  [271] (M 4194271 L L))) (M 883411 (M 1048573 (D (M 4194271 L L)) (D (M 4194271 L L))) (M 1048573 (D (M 4194271
  L L)) (D (M 4194271 L L))))) (M 770047 (D (W 3080185 [271] L)) (M 883411 (D L) (D (D L))))))) (D (M 445183 (M
  524287 (M 1048573 (D L) (D L)) (D L)) (M 524287 (M 770047 (M 1048573 (W 2097145 [271] L) (W 2097145 [271] L))
  (M 883411 L (M 1048573 (D L) (D L)))) (M 770047 (D L) (M 883411 L L)))))))) (M 37591 (M 39103 U (M 75181 (M
  131071 U (W 262141 [127,229,449] (W 524281 [151] (M 524287 (M 585727 U (M 625663 U (M 770047 U (M 1048573 U (D
  (W 2405791 [157] (B 2405791 (W 4235263 [743] (B 4235263 U (M 4811581 U (W 9623161 [2591] (W 16777183 [557] (B
  16777183 (D (M 37486591 (W 74973181 [3659] (B 74973181 (D (D (W 599785441 [233] (W 1199570881 [1171] L)))) (D
  (D (M 299892727 (W 599785453 [233] L) (W 599785453 [233] L)))))) (W 67764223 [179,3659] (B 67764223 (M
  109051903 (D (D L)) (D (M 250202263 (D L) (D L)))) (W 109051903 [1451] (B 109051903 (D (D L)) (W 160169983
  [113] (B 160169983 (D L) (M 250202263 L (D L)))))))))) (W 33554365 [149] (M 37486591 (W 74973181 [3659] (B
  74973181 (D (D L)) (D L))) (W 67764223 [179,3659] (B 67764223 (M 109051903 (D L) (D L)) (W 109051903 [1451] (B
  109051903 (D L) (W 160169983 [113] (B 160169983 L L)))))))))))))) (W 4235263 [353,743] (B 4235263 (D (M
  9623167 (W 16777183 [557] (B 16777183 (W 33554365 [1259] (M 33882103 (D (M 109051903 (D L) (D L))) (D (M
  109051903 L L)))) (W 33554365 [1259] (M 33882103 (D (M 109051903 L L)) (D L))))) (W 16777183 [557] (B 16777183
  (D (M 33882103 (D L) (D L))) (D (M 33882103 (D L) (D L))))))) (D (W 9623167 [2591] (B 9623167 (W 16777183
  [557] (B 16777183 (W 33554365 [1259] (M 37486591 L (W 67764223 [179,3659] (B 67764223 L L)))) (W 33554365
  [149,1259] L))) (W 16777183 [293,557] (B 16777183 (D L) (W 33554365 [149] L))))))))))))))) (M 585727 (M 770047
  U (D (M 2405791 (M 4811581 (M 9623161 (D (W 38492641 [1571] (W 76985281 [3659] (M 76985287 U (D (D (W
  615882289 [233] (W 1231764577 [1171] (M 1231764607 (M 2147483647 (W 4294967293 [151] (W 4798275583 [9241] (B
  4798275583 U (W 9596551165 [28463] (D (D (W 76772409313 [190759] (W 153544818625 [223] (D (D L)))))))))) (W
  4294967293 [151] (M 4798275583 (D (D (D L))) (W 9596551165 [28463] (D (D L)))))) (M 1809154267 (M 2147483647
  (D (W 4798275583 [9241] (B 4798275583 (D (D (D (D (W 153544818625 [223] L))))) (D (D (D L)))))) (D (M
  4798275583 (D (D L)) (D (D L))))) (M 2147483647 (D (W 4798275583 [9241] (B 4798275583 (W 9596551165
  [113,13037] (D (D L))) (W 9596551165 [113,13037,28463] (D L))))) (D (M 4798275583 (W 9596551165 [113,13037] L)
  (W 9596551165 [113,13037,28463] L)))))))))))))) (D (D (W 76985281 [61,3659] (D L))))) (D (D (D L)))) (D (D (M
  9623167 (D L) (W 19246333 [293] L))))))) (M 625663 (D (M 2405791 (W 4811581 [743] (B 4811581 (M 9623161 (D (W
  38492641 [1571] (D (M 76985287 (W 153970573 [373] L) (W 153970573 [373] L))))) (D (D (W 76985281 [61] L)))) (D
  (D (D L))))) (W 4811581 [353,743] (D (M 9623167 (D L) (D L)))))) (M 770047 (D (W 2405791 [157,271] (B 2405791
  (W 4811581 [743] (B 4811581 (W 9623161 [2591] (B 9623161 (D (W 33882067 [1571] (B 33882067 L L))) (D (M
  33882067 L L)))) (W 9623161 [2591] (D L)))) (W 4811581 [353,743] (W 9623161 [2591] (M 9623167 (D L) (D
  L))))))) (D (W 2405791 [157] (B 2405791 (W 4235263 [743] (B 4235263 (M 4811581 (D L) (D L)) (M 4811581 (W
  9623161 [2591] L) (W 9623161 [2591] L)))) (W 4235263 [353,743] (B 4235263 (D L) (D L))))))))))))) (M 131071 (W
  262141 [127,229,449] (W 524281 [151] (M 524287 (M 585727 (M 770047 (M 1048573 (W 2097145 [211,271] (M 4194271
  (M 4811647 (D L) (D L)) (M 4811647 (D L) (D L)))) (W 2097145 [211,271] (M 4194271 (M 4811647 (D L) L) (M
  4811647 L L)))) (M 1048573 (W 2097145 [211] (M 4194271 (M 4811647 L L) L)) (W 2097145 [211] (M 4194271 L L))))
  (M 625663 (M 1048573 (W 2097145 [211] (W 4194271 [743] (B 4194271 L L))) (W 2097145 [211] (W 4194271 [743] (B
  4194271 L L)))) (M 770047 (M 1048573 (W 2097145 [211,271] (W 3909463 [157,743] (B 3909463 L (M 4194271 (M
  4811647 L L) L)))) (W 2097145 [211,271] (W 3909463 [157,743] (B 3909463 L L)))) (M 1048573 (W 2097145 [211] (W
  3909463 [157,743] (B 3909463 L L))) (W 2097145 [211] (W 3909463 [157,743] (B 3909463 L L))))))) (M 585727 (M
  770047 (W 1540093 [211] (W 3080185 [271] L)) (W 1540093 [211] (D L))) (M 625663 (W 1251325 [211] (D L)) (M
  770047 (W 1540093 [211] (W 3080185 [157,271,743] L)) (W 1540093 [211] (W 3080185 [157,743] L)))))))) (W 262141
  [127,229,449] (W 524281 [151] (M 524287 (M 585727 (M 770047 (M 1048573 (W 2097145 [211,271] L) (W 2097145
  [211,271] L)) (M 1048573 (W 2097145 [211] L) L)) (M 625663 (M 1048573 (W 2097145 [211] L) L) (M 770047 (M
  1048573 (W 2097145 [211,271] L) (W 2097145 [211,271] L)) (M 1048573 (W 2097145 [211] L) L)))) (M 585727 (M
  770047 (W 1540093 [211] L) L) (M 625663 (W 1251325 [211] L) (M 770047 (W 1540093 [211] L) L))))))))) (M 39103
  (D (M 131071 (W 262141 [229] (D (M 524287 (M 827023 (M 1048573 (D (M 4194271 L L)) (D L)) (M 1048573 (D (W
  4194271 [743] (B 4194271 L L))) (D (W 4194271 [743] (B 4194271 L L))))) (M 827023 (D L) (D L))))) (W 262141
  [229] (D (M 524287 (M 827023 L (M 1048573 L L)) (M 827023 L L)))))) (M 72643 (M 131071 (D (M 445183 (M 524287
  (M 581143 (M 1048573 L L) (M 1048573 L L)) (M 581143 (D L) L)) (M 524287 (M 581143 (M 770047 (M 1048573 L L)
  (M 1048573 L L)) (M 770047 (M 1048573 L L) L)) (M 581143 (M 770047 L L) L)))) (D (M 445183 L L))) (M 122173 (M
  131071 (W 262141 [229] (W 524281 [151] L)) (W 262141 [229] (W 524281 [151] L))) (M 131071 (M 131317 (M 246271
  (D L) (D L)) (W 246271 [127,199,229,449] (B 246271 (W 492541 [151] L) (W 445183 [151] (B 445183 L (W 524287
  [419] (B 524287 (W 585727 [61] (B 585727 L L)) L))))))) (M 131317 (M 246271 (D L) (D L)) (W 246271
  [127,199,229,449] (B 246271 (W 492541 [151] L) (W 445183 [151] (B 445183 L L))))))))))))))))))))))))))))) (D
  (D (M 571 (M 751 (D (D L)) (D (D L))) (M 751 (D (M 1627 (M 1663 (M 3253 L L) (M 3253 L L)) (M 1663 (D L) (M
  2287 L L)))) (M 1033 (M 1663 L L) (M 1627 L L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_11 : chk 17 c_11 [47,37,19,13,11,7,5,17,31,61] [43,23,3] 47 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_12 : T :=
  M 127 U (M 131 U (M 191 (D (D (M 823 U (D (D (M 4201 (M 8191 (M 9343 U (M 13183 (M 16381 U (D (D (W 131041
  [263] (M 131071 (M 149503 U (M 262111 (M 524221 (M 524287 U (D (W 2097145 [293] (W 4194271 [1231] (B 4194271 U
  (W 8388541 [61] (W 16777081 [1447] (M 30795487 (M 34414591 (M 61590973 (M 67108351 (W 134216701 [3833] (D (M
  492727783 L L))) (W 134216701 [3833] (D L))) (M 67108351 (W 134216701 [3833] (D L)) (W 134216701 [3833] (D
  L)))) (M 61590973 (M 67108351 (D (D L)) (D (D L))) (M 67108351 (D (D L)) (D L)))) (M 34414591 (M 38273023 (M
  67108351 (W 134216701 [3833] (D L)) (W 134216701 [3833] (D L))) (M 67108351 (W 134216701 [3833] (D L)) (W
  134216701 [3833,4987] (D L)))) (M 38273023 (M 67108351 (D (D L)) (D (D L))) (W 67108351 [199] (B 67108351 (D
  L) (W 134216701 [4987] L))))))))))))) (M 524287 (M 1048573 U (W 2097145 [293] (W 4194271 [1231] (B 4194271 U
  (W 8388541 [61,137] (D (M 16777183 (M 30795487 (W 34414591 [761] (B 34414591 (M 61590973 U (M 67108351 U (W
  134216701 [3833] (D (W 536866801 [5197] (W 1073733601 [233] (W 2147467201 [127,8941] (M 2147483647 (D L) (D
  L))))))))) (M 61590973 (M 67108351 (D (D (M 492727783 (W 536866807 [5197] (B 536866807 U (W 1073733613 [233]
  (D (M 2147483647 (W 2202533887 [101] (B 2202533887 (W 4405067773 [109,9241] (W 8810135545 [293,761] (D (W
  35240542177 [131,33773] (D (W 140962168705 [223,28627] (D L))))))) (W 4405067773 [109,9241] (W 8810135545
  [761] (D (W 35240542177 [131,33773] L)))))) (W 2202533887 [101] (B 2202533887 (W 4405067773 [109] (W
  8810135545 [293,761] (D (W 35240542177 [131,33773] L)))) (W 4405067773 [109] (W 8810135545 [761] (D
  L)))))))))) (W 536866807 [5197] (B 536866807 (W 1073733613 [233] (D (M 2147483647 (W 2202533887 [101] (B
  2202533887 (W 4405067773 [9241] (W 8810135545 [293,571] (D (W 35240542177 [131,33773] (D L))))) (W 4405067773
  [9241] (W 8810135545 [571] (D (W 35240542177 [131,33773] L)))))) (W 2202533887 [101] (B 2202533887 (D (W
  8810135545 [293,571] (D (W 35240542177 [131,33773] L)))) (D (W 8810135545 [571] (D L)))))))) (W 1073733613
  [233] (D (M 2147483647 (W 2202533887 [101] (B 2202533887 (W 4405067773 [9241] (W 8810135545 [293,571,761] L))
  (W 4405067773 [9241] (W 8810135545 [571,761] L)))) (W 2202533887 [101] (B 2202533887 (D (W 8810135545
  [293,571,761] L)) (D (W 8810135545 [571,761] L)))))))))))) (D (D (M 492727783 (W 985455565 [233,5197] L) (W
  985455565 [233,5197] L))))) (M 67108351 (D (D (W 536866801 [5197] (M 536866807 (W 1073733613 [233] L) (W
  1073733613 [233] L))))) (D (D (W 536866801 [5197] L))))))) (W 34414591 [761] (B 34414591 (M 38273023 (M
  67108351 U (W 134216701 [3833] (D (W 536866801 [5197] (W 1073733601 [233] (W 2147467201 [127,8941] L)))))) (M
  67108351 (W 134216701 [3833] (D (W 536866801 [5197] (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233]
  L))))) (W 134216701 [3833,4987] (D (W 536866801 [5197] L))))) (M 38273023 (M 67108351 (D (D (W 536866801
  [5197] (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233] L))))) (D (D (W 536866801 [5197] L)))) (W
  67108351 [199] (B 67108351 (D (D (W 536866801 [5197] L))) (W 134216701 [4987] (D L)))))))) (M 30795487 (W
  34414591 [761] (B 34414591 (M 61590973 (M 67108351 (W 134216701 [3833] (D (M 492727783 L L))) (W 134216701
  [3833] (D (M 492727783 L L)))) (M 67108351 (W 134216701 [3833] (D (W 536866801 [5197] L))) (W 134216701 [3833]
  (D L)))) (M 61590973 (M 67108351 (D (D L)) (D (D L))) (M 67108351 (D (D L)) (D (D L)))))) (W 34414591 [761] (B
  34414591 (M 38273023 (M 67108351 (W 134216701 [3833] (D (W 536866801 [5197] L))) (W 134216701 [3833] (D L)))
  (M 67108351 (W 134216701 [3833] (D L)) (W 134216701 [3833,4987] (D L)))) (M 38273023 (M 67108351 (D (D L)) (D
  (D L))) (W 67108351 [199] (B 67108351 (D (D L)) (W 134216701 [4987] L)))))))))))))) (D (W 2097145 [293] (W
  4194271 [1231] (B 4194271 (W 8388541 [61,137] L) (W 8388541 [61,137] L))))))) (D (M 524287 (M 1048447 (M
  1048573 (W 2096893 [293] (B 2096893 (W 4193785 [1231] (M 4194271 (W 8388541 [61] (D L)) (W 8388541 [61] (D
  L)))) (W 4193785 [1231] (M 4194271 (W 8388541 [61] (D L)) (W 8388541 [61] L))))) (W 2096893 [293] (B 2096893
  (W 4193785 [1231] (M 4194271 (W 8388541 [61] L) (W 8388541 [61] L))) (W 4193785 [1231] (M 4194271 (W 8388541
  [61] L) (W 8388541 [61] L)))))) (M 1048573 (W 2097145 [293] (W 4194271 [1231] (B 4194271 (W 8388541 [61] L) (W
  8388541 [61] L)))) (W 2097145 [293] (W 4194271 [1231] (B 4194271 (W 8388541 [61] L) L))))) (M 1048447 (W
  2096893 [293] (B 2096893 (W 4193785 [1231] L) (W 4193785 [1231] L))) (W 2096893 [293] (W 4193785 [1231]
  L))))))) (M 149503 (M 262111 (M 524221 (M 524287 U (D (D (D (D (W 16777153 [1447] L)))))) (M 524287 (M 1048573
  (D (D (W 8388577 [137] (D (W 33554305 [761] (M 34414591 (D (W 137658361 [3833] (D L))) (D (D L)))))))) (D (D
  (W 8388577 [137] (D L))))) (D (D (D L))))) (D (M 524287 (M 1048447 (M 1048573 (M 2096893 (D (D L)) (D (D L)))
  (M 2096893 (D L) (D L))) (M 1048573 (D (D L)) (D (D L)))) (M 1048447 (D L) (D L))))) (M 262111 (M 524221 (M
  524287 (M 1048573 (W 2097145 [293] (W 4194289 [1231] L)) (W 2097145 [293] (W 4194289 [1231] L))) (D (W 2097145
  [293] L))) (M 524287 (M 1048573 (W 2097145 [293] L) (W 2097145 [293] L)) (D (W 2097145 [293] L)))) (D (M
  524287 (M 1048447 (M 1048573 (W 2096893 [293] (B 2096893 L L)) (W 2096893 [293] (B 2096893 L L))) (M 1048573
  (W 2097145 [293] L) (W 2097145 [293] L))) (M 1048447 L L)))))))))) (M 16381 (D (W 65521 [181] (D (M 131071 (M
  149503 (M 210943 (D (M 524287 (M 1048573 (W 2097145 [233] (M 4194271 L L)) (W 2097145 [233] (M 4194271 L L)))
  (D (W 2097145 [233] L)))) (D (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (D L)))) (M 210943
  (D (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (D L))) (M 240607 (D (M 524287 (D L) (D L)))
  (D (M 524287 (M 962431 L L) (M 962431 L L)))))) (M 149503 (M 210943 (D (M 524287 (D L) (D L))) (D (M 524287 (D
  L) (D L)))) (M 210943 (D (M 524287 (D L) L)) (M 240607 (D L) (D L)))))))) (D (D (D (M 131071 (M 149503 (M
  210943 L L) (M 210943 L L)) (M 149503 L L)))))))) (M 9343 (M 13183 (D (D (D (W 131071 [263] (B 131071 (D (D (M
  524287 (D L) (D L)))) (D (D L))))))) (D (D (D L)))) (M 13183 (D (D (D L))) (D (D L))))) (M 8191 (M 9343 (M
  13183 (M 16381 (D (W 65521 [181] (M 67231 (W 131071 [263] (B 131071 (D L) (D L))) (W 131071 [263] (B 131071 (W
  262141 [131,229] L) (W 262141 [131,229] L)))))) (D (D (M 67231 (W 131071 [263] (B 131071 L L)) (W 131071 [263]
  (B 131071 L L)))))) (M 16381 (M 18127 (W 36253 [181] (D (M 131071 (W 262141 [131] L) L))) (W 36253 [181] (M
  67231 (M 131071 L L) (M 78691 (M 131071 L L) (M 131071 L L))))) (M 18127 (D (D (M 131071 L L))) (D (M 67231 L
  L))))) (M 13183 (M 16381 (D (W 65521 [181] (M 67231 (W 131071 [263] (B 131071 L L)) (W 131071 [263] (B 131071
  L L))))) (D (D L))) (M 16381 (M 18127 (W 36253 [181] (D L)) (W 36253 [181] (M 67231 L L))) (M 18127 (D (D L))
  (D (M 67231 L L)))))) (M 9343 (M 13183 (D (D L)) (M 18127 (D L) (D L))) (M 13183 (D (D L)) (M 18127 (D L) (D
  L))))))))))) (M 263 (D (M 823 (M 1051 U (D (D (M 8191 (M 9343 (M 16381 (M 16831 (W 33661 [181] (D L)) (W 33661
  [181] L)) (M 16831 (D L) (D L))) (M 16381 (M 16831 (W 33661 [181] L) (W 33661 [181] L)) (M 16831 (D L) (D
  L)))) (M 9343 (M 16831 (D L) (D L)) (M 16831 L L)))))) (M 1051 (D (D (M 8191 (M 9343 (M 13183 (M 16381 (D L)
  (D L)) (M 16381 (D L) (D L))) (M 13183 (M 16381 (D L) (D L)) (M 16381 L L))) (M 9343 (M 13183 (D L) L) (M
  13183 L L))))) (D (D (M 8191 L L)))))) (M 383 (D (M 823 (M 1531 (M 3061 (M 6121 (M 8191 (M 9343 (M 12241 (M
  16381 (M 24481 (W 48961 [181] L) (W 48961 [181] L)) (M 24481 (D L) (D L))) (M 16381 (D (W 65521 [181] L)) (D
  L))) (M 12241 (M 16381 (M 24481 (W 48961 [181] L) (W 48961 [181] L)) (M 24481 (D L) (D L))) (M 16381 (D L) (D
  L)))) (M 9343 (M 12241 (D L) (D L)) (M 12241 (D L) (D L)))) (M 8191 (M 9343 (M 16381 (D L) (D L)) (M 16381 (D
  L) (D L))) (M 9343 (D L) (D L)))) (D (M 8191 (M 9343 (M 16381 L L) (M 16381 L L)) (M 9343 (D L) (D L))))) (D
  (D (M 8191 L L)))) (M 1531 (M 3061 (D L) (D L)) (D (D L))))) (M 617 (D (D (M 2467 (D L) (D L)))) (M 823 (D (M
  2111 (D L) (D L))) (D (M 2111 L (D L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_12 : chk 17 c_12 [103,73,37,19,13,11,7,5,17,31,61] [47,43,23,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_13 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_13 : chk 17 c_13 [131,127,73,37,19,13,11,7,5,17,31,61] [103,47,43,23,3] 131 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_14 : T :=
  D (M 571 (D (D (D (M 4567 (M 8191 (M 9133 (M 9343 U (M 16381 (M 18541 U (W 37081 [181] (M 73063 U (M 74167 U
  (M 131071 U (M 149503 (W 299005 [131] (M 388111 U (M 524287 U (D (M 1169023 U (W 2338045 [149,233] (W 4676089
  [113] (M 6977611 U (D (W 27910441 [113,1171] (M 33548287 (D (W 99356671 [397] (B 99356671 (D L) (W 151895047
  [457,647,1021] (B 151895047 L L))))) (M 66572383 (W 133144765 [647,1021] L) (M 99356671 L (W 151895047
  [457,647,1021,1381] (B 151895047 L L))))))))))))))) (W 223087 [131] (B 223087 (D (M 524287 (M 1048573 U (M
  1169023 U (W 2338045 [149,233] (W 4676089 [113] (D (W 16777183 [113] (B 16777183 (W 33548287 [1171] (B
  33548287 (D L) (M 66572383 L L))) (W 33548287 [1171] (B 33548287 (D L) L))))))))) (D (M 1169023 (W 2338045
  [233] (W 4676089 [113] (D L))) (W 2338045 [149,233] (W 4676089 [113] (D L))))))) (W 388111 [241] (B 388111 (M
  524287 (M 776221 (M 1048573 (M 1169023 U (M 1333417 U (W 2666833 [233] (D (W 10667329 [103,541] (W 21334657
  [1171] (M 33548287 (M 38273023 (W 76546045 [397] (M 99356287 (D (D (W 794850289 [233] L))) (D (D L)))) (W
  76546045 [397] (W 99356287 [331] (B 99356287 (D (D L)) (D (D L)))))) (M 38273023 (D (M 99356287 (W 198712573
  [1381] (D L)) (W 198712573 [1381] L))) (D (W 99356287 [331] (B 99356287 (W 153064063 [1381] (B 153064063 L (D
  L))) (W 153064063 [1381] (B 153064063 L L))))))))))))) (M 1169023 (W 2338045 [233] (D (W 9352177 [103] (M
  9352183 (W 16777183 [541] (B 16777183 (M 33548287 U (M 38273023 (D (M 99356287 U (W 198712573 [1381] (D (M
  397425151 (W 794850301 [233] (W 1589700601 [349] (W 2147483647 [7247] (B 2147483647 U (M 3179401207 U (D (D (M
  12717604831 U (W 25435209661 [2293] (W 50870419321 [33773] (W 101740838641 [101] (W 203481677281 [223]
  L)))))))))))) (W 794850301 [233] (W 1589700601 [349] (W 2147483647 [7247] (B 2147483647 (D (W 8589934585
  [1447,9241] L)) (D (W 8589934585 [1447] L))))))))))) (D (M 99356287 (W 153064063 [1381] (B 153064063 (D (W
  612256249 [233] (W 1224512497 [349] L))) (D (W 612256249 [233] (W 1224512497 [349] L))))) (W 153064063 [1381]
  (B 153064063 (D (M 397425151 (W 794850301 [233] L) (W 794850301 [233] L))) (D (M 397425151 (W 794850301 [233]
  L) (W 794850301 [233] L))))))))) (M 33548287 (M 38273023 (W 76546045 [397] (M 99356287 (D (D (W 794850289
  [233] L))) (D (D (M 397425151 (W 794850301 [233] L) (W 794850301 [233] L)))))) (W 76546045 [397] (M 99356287
  (D (D L)) (D (D L))))) (M 38273023 (D (M 99356287 (W 198712573 [1381] (D L)) (W 198712573 [1381] (D L)))) (D
  (M 99356287 (W 153064063 [1381] (B 153064063 (D L) (D L))) (W 153064063 [1381] (B 153064063 L (D L))))))))) (W
  16777183 [541] (B 16777183 (M 33548287 (M 38273023 (W 76546045 [397] (M 99356287 (M 149634943 (D L) (D L)) (M
  149634943 (D L) (D L)))) (W 76546045 [397] (M 99356287 (M 149634943 (D L) L) (M 149634943 L L)))) (M 38273023
  (D (M 99356287 (W 149634943 [1381] (B 149634943 (D L) L)) (W 149634943 [1381] (B 149634943 L L)))) (D (M
  99356287 (W 149634943 [1381] (B 149634943 L L)) (W 149634943 [1381] (B 149634943 L L)))))) (M 33548287 (M
  38273023 (W 76546045 [397] (M 99356287 (M 149634943 L L) (M 149634943 L L))) (W 76546045 [397] (M 99356287 L
  L))) (M 38273023 (D (M 99356287 L L)) (D L))))))))) (M 1333417 (W 2666833 [233] (D (W 10667329 [103] (M
  16777183 (M 33548287 (M 42669343 (W 85338685 [397] L) (W 85338685 [397] L)) (M 42669343 (D L) (D L))) (M
  33548287 (M 42669343 (W 85338685 [397] L) (W 85338685 [397] L)) (M 42669343 (D L) L)))))) (W 2666833 [233] (D
  (W 10667329 [103,541] (M 16777183 L L))))))) (M 1048573 (M 1169023 (W 2338045 [233] (M 3104887 (M 6209773 (M
  9352183 U (W 18704365 [541] (M 33548287 (M 38273023 U (W 76546045 [397] (M 149634943 (D (W 598539769 [233] (M
  612366631 (W 1224733261 [1483] (M 2147483647 L L)) (W 1224733261 [1483] (M 2147477503 L L))))) (W 299269885
  [337] (W 598539769 [233] (M 612366631 (W 1224733261 [1483] L) (W 1224733261 [1483] L))))))) (M 38273023 (D (W
  149634943 [1381] (B 149634943 (D (W 598539769 [233] (D L))) (D (W 598539769 [233] (D L)))))) (D (W 149634943
  [1381] (B 149634943 (M 153064063 (D (W 612256249 [233] L)) (D (W 612256249 [233] L))) (M 153064063 (D L) (W
  306128125 [337] L))))))))) (M 9352183 (W 18704365 [541] (M 33548287 (M 38273023 (W 76546045 [397] (D (D (W
  612368353 [233] L)))) (W 76546045 [397] (D (D L)))) (M 38273023 (D (W 153092089 [1381] (D L))) (D (W 153064063
  [1381] (B 153064063 L L)))))) (W 18704365 [541] (M 33548287 (M 38273023 (W 76546045 [397] (M 149634943 L L))
  (W 76546045 [397] (M 149634943 L L))) (M 38273023 (D (W 149634943 [1381] (B 149634943 L L))) (D L)))))) (D (M
  9352183 (W 18704365 [541,907] (M 33548287 (M 38273023 L L) L)) (W 18704365 [541,907] (M 33548287 L L)))))) (M
  1333417 (W 2666833 [233] (M 3104887 (M 6209773 (D (D (M 33548287 (M 42669343 (W 85338685 [397] (D L)) (W
  85338685 [397] (D L))) (M 42669343 (D (W 170677369 [1381] L)) (D L))))) (D (D (M 33548287 (M 42669343 (W
  85338685 [397] L) L) (M 42669343 L L))))) (D (D (W 24839089 [907] L))))) (W 2666833 [233] (M 3104887 (M
  6209773 (W 12419545 [541] (W 24839089 [1171] L)) (W 12419545 [541] (W 24839089 [1171] L))) (D (W 12419545
  [541] L)))))) (M 1169023 (W 2338045 [233] (M 3104887 (M 6209773 (M 9352183 (W 16777183 [541] (B 16777183 (M
  33548287 L L) L)) (W 16777183 [541] (B 16777183 L L))) (M 9352183 (W 16777183 [541] (B 16777183 L L)) (W
  16777183 [541] (B 16777183 L L)))) (D (M 9352183 (W 16777183 [541,907] (B 16777183 L L)) (W 16777183 [541,907]
  (B 16777183 L L)))))) (M 1333417 (W 2666833 [233] (M 3104887 (M 6209773 (D L) (D L)) (D (D L)))) (W 2666833
  [233] (M 3104887 (M 6209773 (W 12419545 [541] L) (W 12419545 [541] L)) (D L))))))) (M 776221 (M 1169023 (W
  2338045 [233] (D (W 9352177 [103] L))) (M 1333417 (W 2666833 [233] (D L)) (W 2666833 [233] (D L)))) (M 1169023
  (W 2338045 [233] (M 3104887 (D L) (D L))) (M 1333417 (W 2666833 [233] (M 3104887 (D L) L)) (W 2666833 [233] (M
  3104887 L L)))))) (M 524287 (M 892351 (M 1048573 (M 1169023 (W 2338045 [233] (W 4676089 [113] (D L))) (W
  2338045 [149,233] (W 4676089 [113] (D L)))) (M 1169023 (W 2338045 [233] (W 4676089 [113] (D L))) (W 2338045
  [149,233] (W 4676089 [113] L)))) (M 1048573 (M 1169023 (W 2338045 [233,523] (W 4676089 [113] (D L))) (W
  1333417 [523] (B 1333417 (W 2666833 [233] (W 5333665 [113] L)) (W 2666833 [149,233] (W 5333665 [113] L))))) (M
  1169023 (W 2338045 [233,523] (W 4676089 [113] L)) (W 1333417 [523] (B 1333417 (W 2666833 [233] (W 5333665
  [113] L)) (W 2666833 [149,233] (W 5333665 [113] L))))))) (M 892351 (M 1169023 (W 2338045 [233] (W 4676089
  [113] L)) (W 2338045 [149,233] L)) (M 1169023 (W 2338045 [233,523] (W 4676089 [113] L)) (W 1333417 [523] (B
  1333417 (W 2666833 [233] L) (W 2666833 [149,233] L)))))))))))))))) (M 18541 (D (M 73063 (M 131071 U (W 262111
  [131] (B 262111 U (D (M 524287 U (W 1048447 [457] (B 1048447 U (D (M 2373247 U (D (D (M 9492991 (W 18985981
  [1531] (D (M 55820131 (W 111640261 [439] L) (W 111640261 [439,8807] L)))) (W 18985981 [1531,1987] (D (M
  55820131 L L))))))))))))))) (M 131071 (W 262111 [131] (B 262111 (M 524221 (M 524287 U (D (M 1169023 U (D (M
  2373247 (M 4194271 U (M 4746493 U (M 6977611 (D (W 27910441 [1447] (D (W 67108351 [563] (B 67108351 (D (M
  223283551 U (D (M 536866807 (W 1073733613 [233] (D (M 2147483647 (W 4294967293 [953] (W 8589934585 [9241] (D
  (W 34359738337 [241] (D (D L)))))) (W 4294967293 [953] (D (D (W 34359738337 [241] L))))))) (W 1073733613 [233]
  (D (M 2147483647 (W 4294967293 [953] (W 8589934585 [761,9241] L)) (W 4294967293 [953] (W 8589934585 [761]
  L))))))))) (D (M 223283551 (D (W 893134201 [233] (W 1786268401 [8941] L))) (D (W 893134201 [233] L))))))))) (D
  (W 27910441 [1171,1447] (D (M 67108351 (W 134216701 [647] L) (W 134216701 [647] L)))))))) (M 4194271 (M
  6977611 (M 9492991 (W 18985981 [1447] (M 33554167 (W 67108333 [563] (W 134216665 [439] (M 223283551 L L))) (W
  67108333 [563] (W 134216665 [439] L)))) (W 18985981 [1447] (M 33554167 (W 67108333 [563] (D L)) (W 67108333
  [563] L)))) (M 9492991 (W 18985981 [1171,1447] (M 33554167 (D (W 134216665 [439,647] L)) (D L))) (W 18985981
  [1171,1447,1987] (M 33554167 (D L) (D L))))) (M 6977611 (M 9492991 (W 18985981 [1447] (D L)) (W 18985981
  [1447] (D L))) (M 9492991 (W 18985981 [1171,1447] (D L)) (W 18985981 [1171,1447,1987] (D L)))))))))) (M 524287
  (M 1048573 U (M 1169023 U (D (M 2373247 (M 4194271 U (M 4746493 U (M 6977611 (W 13955221 [137] (M 16777183 U
  (W 33554365 [761] (W 67108351 [563] (B 67108351 (D (M 223283551 U (D (W 536866807 [5197] (B 536866807 (W
  1073733613 [233] (D (M 2147483647 (W 4294967293 [953] (W 8589934585 [9241] (D (W 34359738337 [131,241] (W
  68719476673 [20897] L))))) (W 4294967293 [953] (D (D L)))))) (W 1073733613 [233] (D (M 2147483647 (W
  4294967293 [953] (W 8589934585 [761,9241] L)) (W 4294967293 [953] (W 8589934585 [761] L)))))))))) (D (M
  223283551 (D (W 893134201 [233,5197] (W 1786268401 [8941] L))) (D (W 893134201 [233,5197] L))))))))) (W
  13955221 [137] (M 16777183 (W 33554365 [761,1171] (M 67108351 (W 134216701 [647] (W 268433401 [1487] L)) (W
  134216701 [647] (W 268433401 [1487] L)))) (W 33554365 [761,1171] (M 67108351 (W 134216701 [647] L) (W
  134216701 [647] L)))))))) (M 4194271 (M 6977611 (W 9492991 [137] (B 9492991 (M 16777183 (W 33554167 [761] (B
  33554167 (W 67108333 [563] (W 134216665 [439] (M 223283551 (D (W 893134201 [233,5197] (M 1073733343 (D (M
  2147483647 U (D (W 8589934585 [1049] (D (W 34359738337 [131,2237,33773] L)))))) (D (M 2147483647 (D (W
  8589934585 [1049,9241] (D (W 34359738337 [131,2237,33773] L)))) (D (W 8589934585 [1049] (D L)))))))) (D (W
  893134201 [233,5197] (M 1073733343 (D (M 2147483647 (W 4294967293 [953] L) (W 4294967293 [953] L))) (D (M
  2147483647 (W 4294967293 [953] L) (W 4294967293 [953] L))))))))) (W 67108333 [563] (W 134216665 [439] (W
  223283551 [229] (B 223283551 (D (W 893134201 [233,5197] L)) (D L))))))) (W 33554167 [761] (B 33554167 (W
  67108333 [563] (W 134216665 [439] (M 223283551 (D L) L))) (W 67108333 [563] (W 134216665 [439] (W 223283551
  [229] (B 223283551 L L))))))) (M 16777183 (W 33554167 [761] (B 33554167 (W 67108333 [563] (D L)) (W 67108333
  [563] (D L)))) (W 33554167 [761] (B 33554167 (W 67108333 [563] (D L)) (W 67108333 [563] (D L))))))) (W 9492991
  [137] (B 9492991 (M 16777183 (W 33554167 [761,1171] (B 33554167 (D (W 134216665 [439,647] L)) (D (W 134216665
  [439,647] L)))) (W 33554167 [761,1171] (B 33554167 (D (W 134216665 [439,647] L)) (D L)))) (W 16777183 [1987]
  (B 16777183 (W 33554167 [761,1171] (B 33554167 (D L) (D L))) (W 33554167 [761,1171] (B 33554167 (D L) (D
  L)))))))) (M 6977611 (W 9492991 [137] (B 9492991 (M 16777183 (W 33554365 [761] (W 67108351 [563] (B 67108351 L
  L))) (W 33554365 [761] (W 67108351 [563] (B 67108351 L L)))) (M 16777183 (W 33554365 [761] (W 67108351 [563]
  (B 67108351 L L))) (W 33554365 [761] L)))) (W 9492991 [137] (B 9492991 (M 16777183 (W 33554365 [761,1171] (M
  67108351 L L)) (W 33554365 [761,1171] L)) (W 16777183 [1987] (B 16777183 (W 33554365 [761,1171] L) (W 33554365
  [761,1171] L))))))))))) (D (M 1169023 (D (M 2373247 (M 4194271 (M 4746493 (W 9352183 [137] (B 9352183 (D (W
  33554167 [761] (B 33554167 L L))) (D L))) (W 9352183 [137] (B 9352183 (D L) (D L)))) (M 4746493 (W 9352183
  [137] (B 9352183 (D L) (D L))) (W 9352183 [137] (B 9352183 (D L) (D L))))) (M 4194271 (W 8388541 [137] (M
  9352183 (M 9492991 (D L) (W 18985981 [1987] L)) (M 9492991 (D L) (W 18985981 [1987] L)))) (W 8388541 [137] (M
  9352183 L L))))) (D (M 2373247 (M 4194271 (M 4746493 (M 6977611 (W 13955221 [137] L) (W 13955221 [137] L)) (M
  6977611 (W 13955221 [137] L) (W 13955221 [137] L))) (M 4746493 (M 6977611 (W 13955221 [137] L) (W 13955221
  [137] L)) (M 6977611 L L))) (M 4194271 (M 6977611 L L) (M 6977611 L L)))))))) (D (M 524287 (M 1048447 (M
  1048573 (M 1169023 (M 2096893 (M 2373247 (M 4194271 (M 4746493 (M 9352183 (D (M 33554167 (W 67108333 [173] (D
  L)) (W 67108333 [173] (D L)))) (D (M 33554167 (W 67108333 [173] L) (W 67108333 [173] L)))) (M 9352183 (D (M
  33554167 (D L) (D L))) (D (M 33554167 (D L) L)))) (M 4746493 (M 9352183 (D (D (W 67108351 [173] (B 67108351 L
  L)))) (D (D L))) (M 9352183 (D (D L)) (D (D L))))) (M 4194271 (D (M 9352183 (M 9492991 (D (M 33554167 L L)) (W
  18985981 [1987] (M 33554167 L L))) (M 9492991 (D (M 33554167 L L)) (W 18985981 [1987] L)))) (D (M 9352183 (M
  9492991 (D L) (W 18985981 [1987] L)) (M 9492991 (D L) (W 18985981 [1987] L)))))) (M 2373247 (M 4194271 (M
  4746493 (M 9352183 (D (M 33554167 L L)) (D (M 33554167 L L))) (M 9352183 (D L) (D L))) (M 4746493 (M 9352183
  (D L) (D L)) (M 9352183 (D L) (D L)))) (M 4194271 (D (M 9352183 (M 9492991 (D L) (W 18985981 [1987] L)) (M
  9492991 (D L) (W 18985981 [1987] L)))) (D (M 9352183 (M 9492991 (D L) (W 18985981 [1987] L)) (M 9492991 (D L)
  (W 18985981 [1987] L))))))) (M 2096893 (M 2373247 (M 4194271 (M 4746493 (M 6977611 (D (D L)) (D (W 27910441
  [1171] L))) (M 6977611 (D L) (D L))) (M 4746493 (M 6977611 (D L) (D L)) (M 6977611 (D L) (D L)))) (M 4194271
  (M 6977611 (M 9492991 L L) (M 9492991 (W 18985981 [1171] L) L)) (M 6977611 (M 9492991 L L) (M 9492991 L L))))
  (M 2373247 (M 4194271 (M 4746493 (M 6977611 (D L) (D L)) (M 6977611 (D L) (D L))) (M 4746493 (M 6977611 (D L)
  (D L)) (M 6977611 (D L) (D L)))) (M 4194271 (M 6977611 L (M 9492991 L L)) (M 6977611 L L))))) (M 1169023 (M
  2096893 (M 2373247 (M 4194271 (M 4746493 (M 9352183 (M 16777183 L L) (M 16777183 L L)) (M 9352183 (M 16777183
  L L) (M 16777183 L L))) (M 4746493 (M 9352183 (M 16777183 L L) (M 16777183 L L)) (M 9352183 (M 16777183 L L)
  (M 16777183 L L)))) (M 4194271 (D (M 9352183 L L)) (D L))) (M 2373247 (M 4194271 (M 4746493 (M 9352183 (M
  16777183 L L) L) (M 9352183 L L)) (M 4746493 (M 9352183 L L) (M 9352183 L L))) (M 4194271 (D L) (D L)))) (M
  2096893 (M 2373247 (M 4194271 (M 4746493 (M 6977611 (D L) (D L)) (M 6977611 L L)) (M 4746493 (M 6977611 L L)
  (M 6977611 L L))) (M 4194271 (M 6977611 L L) (M 6977611 L L))) (M 2373247 (M 4194271 (M 4746493 (M 6977611 L
  L) (M 6977611 L L)) (M 4746493 (M 6977611 L L) (M 6977611 L L))) (M 4194271 (M 6977611 L L) (M 6977611 L
  L)))))) (M 1048573 (M 1169023 (D (M 2373247 (M 4194271 (M 4746493 (M 9352183 (W 18704365 [1531] L) L) (M
  9352183 L L)) (M 4746493 (M 9352183 L L) (M 9352183 L L))) (M 4194271 (D L) (D L)))) (D (M 2373247 (M 4194271
  (M 4746493 (M 6977611 L L) (M 6977611 L L)) (M 4746493 (M 6977611 L L) (M 6977611 L L))) (M 4194271 (M 6977611
  L L) (M 6977611 L L))))) (M 1169023 (D (M 2373247 (M 4194271 (M 4746493 (M 9352183 L L) (M 9352183 L L)) (M
  4746493 (M 9352183 L L) (M 9352183 L L))) (M 4194271 (D L) (D L)))) (D (M 2373247 (M 4194271 (M 4746493 L L)
  L) (M 4194271 L L)))))) (M 1048447 (M 1169023 (M 2096893 (M 2373247 (M 4194271 L L) (M 4194271 L L)) (M
  2373247 (M 4194271 L L) (M 4194271 L L))) (M 2096893 (M 2373247 (M 4194271 L L) (M 4194271 L L)) (M 2373247 (M
  4194271 L L) (M 4194271 L L)))) (M 1169023 (D (M 2373247 (M 4194271 L L) (M 4194271 L L))) (D L))))))) (W
  262111 [131] (B 262111 (M 524221 (M 524287 (M 1048573 (M 1169023 (D (M 2373247 (D L) (D L))) (D (M 2373247 (D
  L) (D L)))) (M 1169023 (D (M 2373247 (D L) (D L))) (D L))) (D (M 1169023 (D L) (D L)))) (M 524287 (M 1048573
  (M 1169023 (D L) (D L)) (M 1169023 (D L) (D L))) (D (M 1169023 (D L) (D L))))) (D (M 524287 (M 1048447 (M
  1048573 (M 1169023 (M 2096893 L L) (M 2096893 L L)) (M 1169023 (M 2096893 L L) (M 2096893 L L))) (M 1048573 (M
  1169023 (D L) (D L)) (M 1169023 (D L) L))) (M 1048447 L L)))))))) (D (M 73063 (M 74167 (M 131071 (W 262111
  [131] (B 262111 (D L) (D L))) (W 262111 [131] (B 262111 (D L) (D L)))) (M 131071 (M 149503 (W 262111 [131] (B
  262111 (M 388111 (M 524221 L L) (M 524221 L L)) (M 388111 L (M 524287 L L)))) (W 223087 [131] (B 223087 (M
  262111 (D L) (D L)) (M 262111 (W 388111 [241] (B 388111 L L)) (W 388111 [241] (B 388111 L L)))))) (M 149503 (W
  262111 [131] (B 262111 (M 388111 L L) (M 388111 L L))) (W 223087 [131] (B 223087 (M 262111 L L) (M 262111 (W
  388111 [241] (B 388111 L L)) L)))))) (M 74167 (M 131071 (W 262111 [131] (B 262111 (D L) (D L))) (W 262111
  [131] (B 262111 L L))) (M 131071 (M 149503 (W 262111 [131] (B 262111 (M 388111 L L) (M 388111 L L))) (W 223087
  [131] (B 223087 (M 262111 (D L) L) (M 262111 (W 388111 [241] (B 388111 L L)) (W 388111 [241] (B 388111 L
  L)))))) (M 149503 (W 262111 [131] (B 262111 L L)) (W 223087 [131] (B 223087 L L)))))))))) (M 9343 (M 16381 (D
  (W 65521 [181] (D (M 131071 (W 262141 [131] (M 388111 U (M 524287 U (D (W 2097145 [233,283,331] (W 4194271
  [113] (B 4194271 (W 8388541 [941,1447] (W 16777081 [113,607] L)) (W 8388541 [941,1447] (W 16777081 [113,607]
  L))))))))) (W 262141 [131] (M 388111 (M 524287 (M 776221 (M 1048573 (W 2097145 [233,331] (D (W 8388577 [103]
  L))) (W 2097145 [233,331] (D L))) (M 1048573 (W 2097145 [233,331] (M 3104887 (D L) (D L))) (W 2097145
  [233,331] (M 3104887 (D L) L)))) (M 776221 (W 1552441 [331] (W 3104881 [233] L)) (W 1552441 [331] (W 3104881
  [233] L)))) (M 524287 (M 1048573 (W 2097145 [233,283,331] (W 4194289 [113] L)) (W 2097145 [233,283,331] (W
  4194289 [113] L))) (D (W 2097145 [233,283,331] L))))))))) (D (D (D (M 131071 (W 262111 [131] (B 262111 (M
  388111 L L) L)) (W 262111 [131] (B 262111 L L))))))) (M 16381 (M 18541 (W 37081 [181] (D (M 131071 (W 262141
  [131] L) (W 262141 [131] L)))) (W 37081 [181] (D (M 74167 (M 131071 (W 262141 [131] L) L) (M 131071 (M 149503
  (W 299005 [131] L) L) L))))) (M 18541 (D (D (M 131071 L L))) (D (D (M 74167 L (M 131071 L L)))))))) (M 9133 (M
  9343 (D (D (M 73063 (M 131071 (W 262141 [131] L) (W 262141 [131] L)) (M 131071 (W 262141 [131] L) (W 262141
  [131] L))))) (M 18541 (D (M 73063 (M 131071 L L) (M 131071 L L))) (D (M 73063 L L)))) (M 9343 (D (D (D L))) (M
  18541 (D (D L)) (D (D L)))))) (M 8191 (M 9343 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (M 18541 (W
  37081 [181] (D L)) (W 37081 [181] (D L))) (M 18541 (D L) (D L)))) (M 9343 (D (D L)) (M 18541 (D L) (D
  L)))))))) (D (M 1663 (D (M 4201 (M 8191 (M 9343 (M 16381 L L) (M 16381 L L)) (M 9343 L L)) (M 8191 (M 9343 (M
  16381 L L) (M 16381 L L)) (M 9343 L L)))) (M 2287 (D (M 8191 (M 9343 L L) L)) (M 3301 (M 4201 (M 8191 L L) (M
  8191 L L)) (M 4201 (M 7591 L L) (M 7591 L L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_14 : chk 17 c_14 [191,127,73,37,19,13,11,7,5,17,31,61] [131,103,47,43,23,3] 191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_15 : T :=
  M 263 (D (D (M 1051 (M 1663 (D (D L)) (M 3301 (D L) (D L))) (M 1663 (D (D L)) (M 3301 L L))))) (M 311 (D (D (D
  (D L)))) (M 383 (M 571 (D (M 1531 (M 3061 (M 4567 (M 6121 (M 8191 (M 9133 L L) L) (M 8191 L L)) (M 6121 L L))
  (M 4567 (M 8191 L L) (M 8191 L L))) (D (M 4567 L L)))) (D (M 1531 (M 1663 (M 3061 (D L) (D L)) (M 2287 (M 3061
  (D L) (D L)) (M 3061 (M 3301 (M 6121 L L) (M 6121 L L)) (M 3301 L (D L))))) (M 1663 (D L) (M 2287 (D L) (M
  3301 L L)))))) (M 571 (M 761 (D (D L)) (D (M 1523 (D L) (D L)))) (M 761 (D (M 1663 (D L) (M 2287 L L))) (M 857
  (D L) (M 1523 (M 1663 (D L) (M 2287 L L)) (M 1663 (M 2111 L L) (M 2111 L L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_15 : chk 17 c_15 [127,73,37,19,13,11,7,5,17,31,61] [191,131,103,47,43,23,3] 191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_16 : T :=
  M 131 (D (D (M 523 (D (M 1663 (D L) (D L))) (D (M 1663 L L))))) (M 191 (D (M 571 (D (D L)) (D (M 1663 L L))))
  (M 263 (D (D L)) (M 311 (D (D L)) (M 383 (M 571 (D L) (D L)) (M 571 (D L) (M 857 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_16 : chk 17 c_16 [73,37,19,13,11,7,5,17,31,61] [127,103,47,43,23,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_17 : T :=
  M 103 (M 127 (M 131 (D (D (M 523 (M 823 (D (D (D (M 8191 (M 9397 (M 16381 (M 18793 (W 37585 [181] L) (W 37585
  [181] L)) (M 18793 (D L) (D L))) (M 16381 (D L) (D L))) (M 9397 (D L) (D L)))))) (D (D (D L)))) (M 823 (D (D
  (D L))) (D (D L)))))) (M 191 (D (D (M 823 (M 1627 (D L) (D L)) (M 1627 (D L) (D L))))) (M 263 (D (M 823 (M
  1051 (D (D L)) (D L)) (M 1051 (D L) (D L)))) (M 383 (D (M 823 (M 1531 (M 1627 (M 3061 L L) (M 3061 L L)) (M
  1627 (D L) (D L))) (M 1531 (M 1627 L (M 3061 L L)) (M 1627 L L)))) (M 443 (M 823 (D L) (D L)) (M 617 (D L) (M
  761 (M 823 (M 1627 L L) (M 1627 L L)) (M 823 (M 887 (D L) (M 1523 L L)) (M 887 (D L) (M 1523 L L)))))))))) (M
  131 (D (D (M 523 (M 823 (D L) (D L)) (M 823 (D L) (D L))))) (M 191 (D (D (M 823 (M 1627 L L) (M 1627 L L))))
  (M 263 (D (M 823 L L)) (M 383 (D L) (M 443 (M 823 L L) (M 617 L (M 823 L L)))))))) (M 127 (M 131 (D (D (M 523
  (D L) (D L)))) (M 191 (D (M 571 (D L) (D L))) (M 263 (D (D L)) (M 311 (D (D L)) (M 383 (M 571 (D L) (D L)) (M
  443 (M 571 (D L) (D L)) (M 571 (M 761 L L) (M 761 L L)))))))) (M 131 (D (D L)) (M 191 (D (M 571 L L)) (M 263
  (D L) (M 311 (D L) (M 383 (M 571 L L) (M 443 L L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_17 : chk 17 c_17 [37,19,13,11,7,5,17,31,61] [73,47,43,23,3] 73 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_18 : T :=
  M 127 U (M 151 U (D (D (M 607 (M 751 U (M 823 U (M 1213 U (D (D (M 5503 (M 8191 U (M 13183 U (M 19423 (D (D (M
  131071 (M 155383 (M 210943 (D (M 524287 (M 770047 (M 1048573 (W 2097145 [271] (M 4194271 U (D (D (W 33554161
  [157] (D (M 67108351 (D (D L)) (D (D L))))))))) (W 2097145 [271] (M 4194271 (D (D (M 16777183 (W 33554167
  [157] (B 33554167 L L)) (W 33554167 [157] (B 33554167 L L))))) (D (D L))))) (M 1048573 (D (M 4194271 (D (D L))
  (D (D L)))) (D (M 4194271 (D L) (D L))))) (M 770047 (D (W 3080185 [271] (M 4194271 (D L) (D L)))) (D (D (M
  4194271 L L)))))) (M 309823 (M 524287 (M 1048573 (D (M 4194271 (D L) (D L))) (D (M 4194271 L L))) (D (D L)))
  (M 524287 (M 770047 (M 1048573 (W 2097145 [271] (M 4194271 L L)) (W 2097145 [271] (M 4194271 L L))) (M 1048573
  (D (M 4194271 L L)) (D (M 4194271 L L)))) (M 770047 (D (W 3080185 [271] L)) (D (D L)))))) (M 210943 (D (M
  524287 (M 770047 (M 1048573 (W 2097145 [271] (M 4194271 L L)) (W 2097145 [271] (M 4194271 L L))) (M 1048573 (D
  L) (D L))) (M 770047 (D L) (D L)))) (M 309823 (M 524287 (M 1048573 (D L) (D L)) (D L)) (M 524287 (M 770047 (M
  1048573 (W 2097145 [271] L) (W 2097145 [271] L)) (M 1048573 (D L) (D L))) (M 770047 (D L) (D L)))))) (M 155383
  (M 210943 (D (M 524287 (M 770047 (M 1048573 (W 2097145 [271] L) (W 2097145 [271] L)) (M 1048573 (D L) (D L)))
  (M 770047 (D L) (D L)))) (M 309823 (M 524287 (D L) (D L)) (M 524287 (M 770047 (M 1048573 (W 2097145 [271] L)
  L) (M 1048573 L L)) (M 770047 (D L) L)))) (M 210943 (D (M 524287 (M 770047 (M 1048573 L L) (M 1048573 L L)) (M
  770047 L L))) (M 309823 (M 524287 (D L) L) (M 524287 (M 770047 L L) L))))))) (D (D (M 131071 (M 210943 (D L)
  L) (M 210943 L L))))))) (M 8191 (M 13183 (M 16381 U (M 19423 (D (D (W 131071 [211,263] (B 131071 U (M 155383
  (M 262111 U (D (M 524287 U (M 770047 U (M 1048447 U (W 2069503 [167] (B 2069503 U (M 2478403 U (M 4534951 (W
  9069901 [1607] (W 18139801 [1531] (W 36279601 [769] (W 72559201 [3659] L)))) (W 9069901 [1607] (W 18139801
  [1531] (W 36279601 [769,3299] L)))))))))))) (M 262111 (M 524221 (M 524287 U (M 770047 U (D (M 2069503 (D (D (D
  (W 33112033 [1447] L)))) (M 2478403 (D (M 6681511 (D (W 26726041 [1447] L)) (D (W 26726041 [1447] L)))) (W
  4534951 [317] (B 4534951 (D (W 18139801 [1447] L)) (M 6681511 (D L) (D L))))))))) (M 524287 (M 770047 U (M
  1048573 (M 2069503 U (M 2478403 U (W 4534951 [317] (B 4534951 U (M 6681511 (W 13363021 [137] (D (W 53452081
  [607,761,3659] (D (D (M 213808351 U (D (W 855233401 [233,401,1171,5197] (D (M 2147477503 (M 2147483647 (M
  3153719551 (W 6307439101 [431,9241] (W 12614878201 [25097] L)) (W 5024496271 [431,9241] (B 5024496271 (W
  10048992541 [25097] L) (W 10048992541 [25097] L)))) (M 3153719551 (W 6307439101 [431] L) (W 5024496271 [431]
  (B 5024496271 L L)))) (M 2147483647 (M 3153719551 (W 6307439101 [431,9241] L) (W 5024496271 [431,9241] (B
  5024496271 (W 10048992541 [25097] L) (W 10048992541 [25097] L)))) (M 3153719551 (W 6307439101 [431] L) (W
  5024496271 [431] (B 5024496271 L L)))))))))))))) (W 13363021 [137] (D (M 26726047 (W 53452093 [607,761,3659]
  (B 53452093 (D (D L)) (D (D L)))) (W 53452093 [607,761,2693,3299,3659] (M 58424383 (M 90166183 (D L) (W
  180332365 [113] L)) (M 90166183 (D L) (W 180332365 [109,113,661] L)))))))))))) (M 2069503 (D (D (W 16556017
  [137] (M 16777183 (W 33554365 [761] L) (W 33554365 [761] L))))) (M 2478403 (D (M 6681511 (W 13363021 [137] (M
  16777183 (W 33554365 [761] L) (W 33554365 [761] L))) (W 13363021 [137] (M 16777183 (M 26726047 L L) (M
  26726047 L L))))) (W 4534951 [317] (B 4534951 (W 9069901 [137] (M 16777183 (W 33554365 [761] L) L)) (M 6681511
  (W 13363021 [137] (M 16777183 L L)) (W 13363021 [137] (M 16777183 L L))))))))) (M 770047 (D (W 3080185 [271]
  (M 4534951 (W 9069901 [137] L) (M 6681511 (W 13363021 [137] L) (W 13363021 [137] L))))) (D (M 2069503 (D (D
  L)) (M 2478403 (D L) (W 4534951 [317] (B 4534951 L (M 6681511 L L))))))))) (D (M 524287 (M 770047 (M 1048447
  (M 1048573 (W 2096893 [271] (B 2096893 (D (M 4534951 (D (D L)) (M 6681511 (D L) (D L)))) (D (M 4534951 (D (D
  L)) (M 6681511 (D L) (D L)))))) (W 2096893 [271] (B 2096893 (D (M 4534951 (D L) (M 6681511 (D L) (D L)))) (D
  (M 4534951 (D L) (M 6681511 L L)))))) (M 1048573 (W 2097145 [271] (D (M 4534951 (D L) (M 6681511 L L)))) (W
  2097145 [271] (D (M 4534951 L L))))) (M 1048447 (M 1048573 (M 2069503 (M 2096893 (D (D L)) (D (D L))) (M
  2096893 (M 2478403 (D (M 6681511 L L)) (W 4534951 [317] (B 4534951 (D L) (M 6681511 L L)))) (M 2478403 (D (M
  6681511 L L)) (W 4534951 [317] (B 4534951 (D L) (M 6681511 L L)))))) (M 2069503 (M 2096893 (D (D L)) (D L)) (M
  2096893 (M 2478403 (D L) (W 4534951 [317] (B 4534951 L (M 6681511 L L)))) (M 2478403 (D L) (W 4534951 [317] (B
  4534951 L L)))))) (M 1048573 (W 2069503 [167] (B 2069503 (D L) (M 2478403 (D L) (W 4534951 [317] (B 4534951 L
  L))))) (W 2069503 [167] (B 2069503 (D L) (M 2478403 (D L) (W 4534951 [317] (B 4534951 L L)))))))) (M 770047 (M
  1048447 (W 2096893 [271] (B 2096893 (D L) (D L))) (W 2096893 [271] (D L))) (M 1048447 (M 2069503 (M 2096893 (D
  L) (D L)) (M 2096893 (M 2478403 L (W 4534951 [317] (B 4534951 L L))) (M 2478403 L L))) (W 2069503 [167] (B
  2069503 L L)))))))))))) (D (M 52201 (D (W 131071 [263] (B 131071 (M 262111 (W 524221 [179] L) (W 524221 [179]
  L)) (M 262111 (W 524221 [179] L) (W 524221 [179] L))))) (D (W 131071 [211,263] (B 131071 (M 208807 (M 262111
  (D L) (D L)) (M 262111 (D L) (D L))) (M 208807 (M 262111 L L) (M 262111 L L))))))))) (M 16381 (M 19423 (W
  38845 [181] (D (W 131071 [211] (B 131071 (W 155383 [239] (B 155383 (M 210943 (D (M 524287 (M 770047 U (M
  1048573 U (M 2069503 (W 4139005 [233] (M 4194271 (D (D (M 16777183 (W 33548287 [157] (B 33548287 (M 33554167
  (W 67108333 [397] (D (D L))) (W 67108333 [397] (D (W 268433329 [229] L)))) (M 33554167 (D (W 134216665 [1381]
  (D L))) (D (W 134216665 [1381] L))))) (W 33548287 [157] (B 33548287 (M 33554167 (W 67108333 [397] (D L)) (W
  67108333 [397] (D L))) (M 33554167 (D (W 134216665 [1381] L)) (D (W 134216665 [1381] L)))))))) (D (D (M
  16777183 (W 33548287 [157] (B 33548287 (D L) (D L))) (W 33548287 [157] (B 33548287 (D L) (D L)))))))) (W
  3079627 [233] (B 3079627 (M 4194271 (D (D (M 16777183 (W 33554167 [157] (B 33554167 (D L) (D L))) (W 33554167
  [157] (B 33554167 (D L) (D L)))))) (D (D (M 16777183 (W 33554365 [157] L) (W 33554365 [157] L))))) (M 4194271
  (D (D (M 16777183 (W 33548287 [157,769,3299] (B 33548287 L L)) (W 33548287 [157,769,3299] (B 33548287 L L)))))
  (D (D (M 16777183 (W 33548287 [157,769,3299] (B 33548287 L L)) (W 33548287 [157,769,3299] (B 33548287 L
  L))))))))))) (M 770047 (D (W 3080185 [233,271] (M 4194271 (D (D L)) (D (D L))))) (D (M 2069503 (W 4139005
  [233] (M 4194271 (D L) (D L))) (W 3079627 [233] (B 3079627 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D
  L))))))))) (M 309823 (M 524287 (M 1048573 (W 2097145 [233] (M 4194271 (D (D L)) (D (D L)))) (W 2097145 [233]
  (M 4194271 (D L) (D L)))) (D (W 2097145 [233] (M 4194271 L L)))) (M 524287 (M 566911 (M 770047 (M 1048573 (W
  2097145 [233,271] (M 4194271 (W 8388541 [1091] (D L)) (W 8388541 [1091] (D L)))) (W 2097145 [233,271] (M
  4194271 (W 8388541 [1091] L) (W 8388541 [1091] L)))) (M 1048573 (W 2097145 [233] (M 3079627 (M 4194271 (W
  8388541 [1091] L) (W 8388541 [1091] L)) (M 4194271 (W 8388541 [1091] L) (W 8388541 [1091] L)))) (W 2097145
  [233] (M 3079627 (M 4194271 (W 8388541 [1091] L) L) (M 4194271 (W 8388541 [1091] L) L))))) (M 770047 (M
  1048573 (W 2097145 [233,271] (M 4194271 (D L) (D L))) (W 2097145 [233,271] (M 4194271 (D L) L))) (W 1048573
  [109] (B 1048573 (M 2069503 (W 4139005 [233] L) (W 3079627 [233] (B 3079627 (M 4194271 L L) (M 4194271 L L))))
  (M 2069503 (W 4139005 [233] L) (W 3079627 [233] (B 3079627 L (M 4194271 L L)))))))) (M 566911 (M 770047 (D (W
  3080185 [233,271] (M 4194271 L L))) (D (W 3079627 [233] (B 3079627 L L)))) (M 770047 (D (W 3080185 [233,271]
  L)) (W 1540093 [109] (M 2069503 L (W 3079627 [233] (B 3079627 L L))))))))) (M 210943 (D (M 524287 (M 770047 (M
  1048573 (W 2097145 [233,271] (M 4194271 L L)) (W 2097145 [233,271] (M 4194271 L L))) (M 1048573 (M 2069503 (W
  4139005 [233] L) (W 3079627 [233] (B 3079627 L L))) (M 2069503 (W 4139005 [233] L) (W 3079627 [233] (B 3079627
  L L))))) (M 770047 (D (W 3080185 [233,271] L)) (D (M 2069503 L L))))) (M 309823 (M 524287 (M 1048573 (W
  2097145 [233] L) (W 2097145 [233] L)) (D (W 2097145 [233] L))) (M 524287 (M 566911 (M 770047 (M 1048573 (W
  2097145 [233,271] L) (W 2097145 [233,271] L)) (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L))) (M 770047
  (M 1048573 (W 2097145 [233,271] L) (W 2097145 [233,271] L)) (W 1048573 [109] (B 1048573 (M 2069503 L L) (M
  2069503 L L))))) (M 566911 (M 770047 (D L) (D L)) (M 770047 (D L) (W 1540093 [109] L)))))))) (W 155383 [239]
  (B 155383 (M 210943 (D (M 524287 (M 770047 (M 1048573 (W 2097145 [233,271] (D L)) (W 2097145 [233,271] (D L)))
  (M 1048573 (M 2069503 L (W 3079627 [233] (B 3079627 L L))) (M 2069503 L L))) (M 770047 (D L) (D L)))) (M
  309823 (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (D L)) (M 524287 (M 566911 (M 770047 (M
  1048573 (W 2097145 [233,271] L) (W 2097145 [233,271] L)) (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)))
  (M 770047 (M 1048573 (W 2097145 [233,271] L) (W 2097145 [233,271] L)) (W 1048573 [109] (B 1048573 (M 2069503 L
  L) (M 2069503 L L))))) (M 566911 (M 770047 (D L) (D L)) (M 770047 (D L) (W 1540093 [109] L)))))) (M 210943 (D
  (M 524287 (M 770047 (M 1048573 (W 2097145 [233,271] L) (W 2097145 [233,271] L)) (M 1048573 (M 2069503 L L) (M
  2069503 L L))) (M 770047 (D L) (D L)))) (M 309823 (M 524287 (D L) (D L)) (M 524287 (M 566911 (M 770047 (M
  1048573 L L) (M 1048573 L L)) (M 770047 (M 1048573 L L) (W 1048573 [109] (B 1048573 L L)))) (M 566911 (M
  770047 L L) (M 770047 L L))))))))))) (W 38845 [181] (M 52201 (D (M 131071 (M 210943 (W 421885 [179] L) (M
  309823 L L)) (M 210943 (W 421885 [179] L) (M 309823 L L)))) (D (W 131071 [211] (B 131071 (W 208807 [239] (B
  208807 (M 210943 (D L) (M 309823 L L)) (M 210943 (D L) (M 309823 L L)))) (W 208807 [239] (B 208807 L L))))))))
  (M 19423 (D (D (W 131071 [211] (B 131071 (W 155383 [239] (B 155383 (M 210943 (M 262111 (D L) L) (M 262111 L
  L)) (M 210943 (M 262111 L L) (M 262111 L L)))) (W 155383 [239] (B 155383 (M 210943 L L) (M 210943 L L)))))))
  (D (M 52201 (D L) (D L)))))) (M 13183 (M 19423 (D (D (W 131071 [211,263] (B 131071 L L)))) (D (M 52201 (D L)
  (D L)))) (M 19423 (D (D L)) (D (M 52201 L L))))))))))) (M 751 (M 823 U (D (D (M 5503 (M 6007 (M 8191 (M 13183
  (M 16381 U (D (W 65521 [167] (W 131041 [263] (M 131071 (W 262111 [317] (B 262111 (M 500953 (M 524221 (M 524287
  (M 1048573 (D (M 4007623 L L)) (D L)) (D (D L))) (M 524287 (M 1048573 (D L) (D L)) (D (D L)))) (M 524221 (M
  524287 (M 913063 (M 1048573 (D L) (D L)) (M 1048573 (D L) (D L))) (M 913063 (D L) (D L))) (M 524287 (M 913063
  (M 1048573 (D L) (D L)) (M 1048573 (D L) (D L))) (M 913063 (D L) (D L))))) (M 500953 (M 524287 (M 1048447 (M
  1048573 (M 2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 L L)) (M 524287 (M 913063 (M
  1048447 (M 1048573 (M 2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 (M 1048573 (M 2096893
  L L) (M 2096893 L L)) (M 1048573 (W 2097145 [353] L) (W 2097145 [353] L)))) (M 913063 L L))))) (W 262111 [317]
  (B 262111 (M 500953 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (M 913063 L
  L) (M 913063 L L)) (M 524287 (M 913063 L L) (M 913063 L L)))) (M 500953 (M 524287 (M 1048447 L L) L) (M 524287
  (M 913063 L L) (M 913063 L L)))))))))) (M 16381 (D (W 65521 [167,181] (D (M 131071 (W 210943 [317] (B 210943
  (D (M 524287 (M 622477 (M 1048573 L L) (M 913063 L L)) (M 622477 L L))) (D (M 524287 (M 622477 L L) L)))) (W
  210943 [317] (B 210943 (D L) (D L))))))) (D (W 65521 [167] (D (M 131071 (W 210943 [317] (B 210943 L L)) (W
  210943 [317] (B 210943 L L)))))))) (M 13183 (D (W 52729 [167] (D L))) (D (W 52729 [167] (D L))))) (M 8191 (M
  13183 (M 16381 (M 28537 (W 57073 [181] (B 57073 (W 114145 [263] (M 131071 (D L) (D L))) (W 114145 [263] (M
  131071 (D L) L)))) (W 57073 [167,181] (W 114145 [263] L))) (M 28537 (M 57073 (W 114145 [263] L) (W 114145
  [263] L)) (W 57073 [167] (W 114145 [263] L)))) (M 16381 (M 28537 (W 57073 [181] (B 57073 (D L) (D L))) (W
  57073 [167,181] (D L))) (M 28537 (D L) (W 57073 [167] L)))) (M 13183 (D (M 28537 (D L) (W 57073 [167] L))) (D
  (M 28537 L (W 57073 [167] L)))))) (M 6007 (M 8191 (M 13183 (M 16381 (D (W 65521 [167,181] (W 131041 [263] L)))
  (D (W 65521 [167] (W 131041 [263] L)))) (M 16381 (D (W 65521 [167,181] L)) (D (W 65521 [167] L)))) (M 13183 (D
  (W 52729 [167] L)) (D (W 52729 [167] L)))) (M 8191 (M 13183 (M 16381 (M 28537 (W 57073 [181] L) (W 57073
  [167,181] L)) (M 28537 (D L) (W 57073 [167] L))) (M 16381 (M 28537 (W 57073 [181] L) (W 57073 [167,181] L)) (M
  28537 (D L) (W 57073 [167] L)))) (M 13183 (D L) (D L)))))))) (M 823 (D (D (M 3571 (M 5503 (M 8191 (M 16381 (D
  (W 65521 [181] (W 131041 [229] (M 131071 (D (M 457087 L L)) (D (M 457087 L L)))))) (D (D (W 131041 [229] L))))
  (D (D (D L)))) (M 8191 (M 16381 (D (W 65521 [181] L)) (D (D L))) (D (D L)))) (M 5503 (M 8191 (M 16381 (D (W
  65521 [167,181] L)) (D (W 65521 [167] L))) (D (D L))) (M 8191 (M 16381 (D L) (D L)) (D (D L))))))) (D (D (M
  3571 (M 5503 (M 8191 (M 13183 L L) L) (M 8191 L L)) (M 5503 (M 8191 (M 13183 L L) L) (M 8191 L L)))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_18 : chk 17 c_18 [103,47,43,19,13,11,7,5,17,31,61] [37,23,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_19 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_19 : chk 17 c_19 [151,127,47,43,19,13,11,7,5,17,31,61] [103,37,23,3] 151 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_20 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_20 : chk 17 c_20 [1117,751,607,127,47,43,19,13,11,7,5,17,31,61] [151,103,37,23,3] 1117 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_21 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_21 : chk 17 c_21 [1213,751,607,127,47,43,19,13,11,7,5,17,31,61] [1117,151,103,37,23,3] 1213 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_22 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_22 : chk 17 c_22 [5503,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [1213,1117,151,103,37,23,3] 5503 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_23 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_23 : chk 17 c_23 [6007,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [5503,1213,1117,151,103,37,23,3] 6007 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_24 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_24 : chk 17 c_24 [16381,8191,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [6007,5503,1213,1117,151,103,37,23,3] 16381 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_25 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_25 : chk 17 c_25 [19423,8191,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [16381,6007,5503,1213,1117,151,103,37,23,3] 19423 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_26 : T :=
  D (M 131071 U (M 190753 U (M 262111 U (W 524221 [179] (M 524287 (M 1048447 U (M 1048573 U (M 1689607 U (D (M
  3405823 U (M 6152191 U (M 6758431 U (W 13259053 [541] (B 13259053 U (W 16777183 [113,1531] (B 16777183 U (M
  26726911 U (W 49211527 [281,887] (B 49211527 (M 54493183 U (D (W 217972729 [109] (W 435945457 [227,563] (W
  871890913 [233] (W 1743781825 [61] (W 2147483647 [61] (B 2147483647 (M 4261412863 U (W 6920634367 [9241] (B
  6920634367 U (M 6975114247 U (W 13950228493 [137,157] (W 27900456985 [647,10939] (D (W 111601827937 [20897] (W
  199995645727 [223] (B 199995645727 (W 399991291453 [331] (D L)) (W 399991291453 [331] (W 799982582905
  [109,233] L)))))))))))) (M 4261412863 (M 6975114247 (D (W 27900456985 [41491] (D (D L)))) (W 13950228493 [137]
  (W 27900456985 [10939] (D L)))) (M 6920634367 (D (D (D L))) (M 6975114247 (W 13950228493 [157] (W 27900456985
  [41491] (D L))) (W 13950228493 [137,157] (W 27900456985 [647,10939] (D L)))))))))))))) (M 54493183 (D (W
  217972729 [109] (W 435945457 [563] (W 871890913 [233,571] (M 1254494431 (W 2147483647 [61] (B 2147483647 (M
  2508988861 (M 4261412863 (W 5017977721 [9241,33601] (B 5017977721 (W 10035955441 [1447] (D (D (W 80287643521
  [20897] L)))) (W 10035955441 [1447] (D (D L))))) (W 5017977721 [9241,33601] (B 5017977721 (W 10035955441
  [1447] (W 20071910881 [193] (D L))) (W 10035955441 [1447] (W 20071910881 [193] L))))) (M 4261412863 (W
  8522825725 [9241,33601] (W 17045651449 [1447] L)) (W 8522825725 [9241,33601] (W 17045651449 [193,1447] L))))
  (M 2508988861 (M 4261412863 (W 5017977721 [33601] (B 5017977721 (W 10035955441 [1447] (D L)) (W 10035955441
  [1447] (D L)))) (W 5017977721 [33601] (B 5017977721 (W 10035955441 [1447] (W 20071910881 [193] L)) (W
  10035955441 [1447] (W 20071910881 [193] L))))) (M 4261412863 (W 8522825725 [33601] (W 17045651449 [1447] L))
  (W 8522825725 [33601] L))))) (M 1562466013 (M 2147483647 (D (W 8589934585 [9241] (D L))) (D (D L))) (M
  1574961151 (W 2147483647 [61] (B 2147483647 (W 4261412863 [3659] (B 4261412863 (W 8522825725 [9241,33601] (W
  17045651449 [1447] L)) (W 8522825725 [9241,33601] (W 17045651449 [193,1447] L)))) (W 4261412863 [3659] (B
  4261412863 (W 8522825725 [33601] (W 17045651449 [1447] L)) (W 8522825725 [33601] (W 17045651449 [193,1447]
  L)))))) (W 2147483647 [61] (B 2147483647 (W 4261412863 [3659] (B 4261412863 (W 8522825725 [9241,33601] (W
  17045651449 [1447] L)) (W 8522825725 [9241,33601] (W 17045651449 [193,1447] L)))) (W 4261412863 [3659] (B
  4261412863 (W 8522825725 [33601] L) (W 8522825725 [33601] L)))))))))))) (M 108973063 (W 217946125 [109] (W
  435892249 [563] (W 871784497 [233] (M 1254494431 L L)))) (W 159860863 [109] (B 159860863 (D (W 639443449
  [233,563] (D L))) (W 319721725 [15391] (W 639443449 [227,233,563] (W 1254494431 [571] (B 1254494431 L
  L)))))))))))))))))))))) (M 1048447 (M 1689607 (M 2096893 U (W 4193785 [251] (M 6152191 (D (D (M 26726911 (M
  49217527 (D L) (D L)) (M 49217527 (D L) (D L))))) (D (D (M 26726911 (D L) (D L))))))) (M 2096893 (M 3405823 (M
  6152191 (D (M 13259053 U (W 26518105 [113] (M 26726911 (M 49217527 U (D (D (M 196870111 U (D (M 532610821 (W
  1065221641 [233,821] (D (M 2147483647 (W 3421044607 [1123] (B 3421044607 (W 6842089213 [9241] (W 12599687167
  [107] (B 12599687167 L L))) (W 6842089213 [9241] (M 12599687167 L L)))) (W 3421044607 [1123] (B 3421044607 (D
  (W 12599687167 [107] (B 12599687167 L L))) (D L)))))) (W 1065221641 [233,487,821] (D (M 2147483647 (W
  3421044607 [1123] (B 3421044607 (M 4261412863 (W 8522825725 [107,9241,21407] L) (W 8522825725
  [107,2267,9241,21407] L)) (M 4261412863 (W 8522825725 [9241,21407] L) (W 8522825725 [2267,9241,21407] L)))) (W
  3421044607 [1123] (B 3421044607 (M 4261412863 L L) (M 4261412863 L L)))))))))))) (M 49217527 (M 98435053 (D (D
  (W 532610821 [563] (B 532610821 (W 1065221641 [103,233] (D L)) (W 1065221641 [103,233,487] (D L)))))) (D (D (W
  532610821 [563] (B 532610821 (W 1065221641 [233] L) (W 1065221641 [233,487] L)))))) (D (D (M 196870111 (D L)
  (D L))))))))) (D (M 13259053 (D (D (D L))) (W 26518105 [113] (M 26726911 (W 53453821 [281] (D L)) (W 53453821
  [281] (D L))))))) (M 6152191 (M 6758431 (D (W 26726911 [2113] (B 26726911 (M 49217527 (D L) (D L)) (M 49217527
  (D L) (D L))))) (M 13259053 (D (M 49217527 (M 54493183 L L) L)) (W 26518105 [113] (M 26726911 (M 49217527 (M
  54493183 L L) L) (M 49217527 L L))))) (M 6758431 (D (W 26726911 [2113] (B 26726911 (D L) (D L)))) (M 13259053
  (D (D L)) (W 26518105 [113] (M 26726911 (W 53453821 [281] L) (W 53453821 [281] L))))))) (M 3405823 (M 6152191
  (D (M 13259053 (D (M 49217527 L L)) (W 26518105 [113] (M 26726911 (M 49217527 L L) (M 49217527 L L))))) (D (M
  13259053 (D L) (W 26518105 [113] L)))) (M 6152191 (M 6758431 (D (W 26726911 [2113] (B 26726911 L L))) (M
  13259053 (D L) (W 26518105 [113] L))) (M 6758431 (D (W 26726911 [2113] (B 26726911 L L))) (M 13259053 (D L) (W
  26518105 [113] L))))))) (M 1689607 (D (W 6152191 [251] (B 6152191 (D L) (W 12304381 [541] L)))) (D (M 3405823
  (M 6152191 (D L) (W 12304381 [541] L)) (M 6152191 (M 6758431 (D L) (M 13259053 L L)) (M 6758431 L (W 13259053
  [541] (B 13259053 L L)))))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_26 : chk 17 c_26 [52201,8191,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [19423,16381,6007,5503,1213,1117,151,103,37,23,3] 52201 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_27 : T :=
  D (M 131071 (M 190753 (M 208807 (M 262111 U (D (M 524287 (M 1048447 (M 1048573 U (M 2096893 (M 3405823 U (M
  4194271 U (W 8388541 [199] (D (M 16777183 (D (M 54493183 (M 67108351 U (W 134216701 [137] (D (W 536866801
  [7841] (W 1073733601 [233] (W 2147467201 [8941] L)))))) (M 67108351 (W 134216701 [137] (D (W 536866801 [7841]
  (M 536866807 (W 1073733613 [233,829] (D L)) (W 1073733613 [233,829] (D L)))))) (W 134216701 [137] (D (W
  536866801 [7841] (W 1073733601 [233,829] L))))))) (D (M 54493183 (M 67108351 (W 134216701 [137] (D (W
  536866801 [7841] L))) (W 134216701 [137] (D L))) (M 67108351 (W 134216701 [137] (D L)) (W 134216701 [137] (D
  L)))))))))) (M 3405823 (M 4194271 (W 8388541 [199] (D (M 16777183 U (M 33554167 (D (W 134216665 [137] (D (W
  536866657 [7841] (W 1073733313 [233] (M 1073733343 U (D (M 2147483647 (D (W 8588877823 [9241,53197] (B
  8588877823 (D (W 34355511289 [89563] (D (W 137422045153 [20627,20897] L)))) (D (W 34355511289 [89563] (D
  L)))))) (D (W 8588877823 [53197] (B 8588877823 (D (W 34355511289 [89563] L)) (D (W 34355511289 [89563]
  L))))))))))))) (D (W 134216665 [137] (W 268433329 [229] (W 536866657 [7841] L)))))))) (W 8388541 [199] (D (M
  16777183 (D (M 67108351 (W 134216701 [137] L) (W 134216701 [137] L))) (D (M 67108351 L L)))))) (M 4194271 (W
  8388541 [199] (D (M 16777183 (M 33554167 (M 54493183 (W 108986365 [137] L) (W 108986365 [137] L)) (M 54493183
  (W 108986365 [137] L) (W 108986365 [137] L))) (M 33554167 (M 54493183 (W 108986365 [137] L) L) (M 54493183 L
  L))))) (W 8388541 [199] (D (M 16777183 (D L) (D L)))))))) (M 1048573 (D (M 3405823 (M 4194271 (W 8388541 [199]
  (W 16777081 [1531] (D (M 33554167 (D (W 134216665 [137] (D (W 536866657 [7841] (W 1073733313 [233] (M
  1073733343 (D (M 2147477503 U (M 2147483647 U (W 4294967293 [33601] (W 8589934585 [53197] (D (W 34359738337
  [89563] (W 68719476673 [709] (W 137438953345 [20627] (W 274877906689 [223] (M 318644493367 (D (D L)) (W
  637288986733 [252691] (D L))))))))))))) (D (M 2147477503 (M 2147483647 (W 4294967293 [33601] (W 8589934585
  [9241,53197] (D (W 34359738337 [89563] (W 68719476673 [709] (W 137438953345 [20627] (W 274877906689 [223,1511]
  (M 318644493367 (W 637288986733 [1109] (D L)) (W 637288986733 [1109] (D L)))))))))) (W 4294967293 [33601] (W
  8589934585 [53197] (D (W 34359738337 [89563] L))))) (M 2147483647 (W 4294967293 [33601] (W 8589934585
  [9241,53197] (D (W 34359738337 [89563] (W 68719476673 [709] L))))) (W 4294967293 [33601] (W 8589934585 [53197]
  (D L)))))))))))) (D (W 134216665 [137] (W 268433329 [229] (W 536866657 [7841] L)))))))) (W 8388541 [199] (W
  16777081 [1531] (D (D L))))) (M 4194271 (W 8388541 [199] (W 16777081 [1531] (D (M 33554167 (M 54493183 (W
  108986365 [137] L) L) (M 54493183 L L))))) (W 8388541 [199] (W 16777081 [1531] (D L)))))) (D (M 3405823 (M
  4194271 (W 8388541 [199] (W 16777081 [1531] L)) (W 8388541 [199] (W 16777081 [1531] L))) (M 4194271 (W 8388541
  [199] (W 16777081 [1531] L)) (W 8388541 [199] (W 16777081 [1531] L))))))) (M 1048447 (M 2096893 (M 3405823 (M
  4194271 (W 8388541 [199] (D L)) (W 8388541 [199] L)) (M 4194271 (W 8388541 [199] L) (W 8388541 [199] L))) (M
  3405823 (M 4194271 (W 8388541 [199] L) (W 8388541 [199] L)) (M 4194271 (W 8388541 [199] L) (W 8388541 [199]
  L)))) (D (M 3405823 (M 4194271 (W 8388541 [199] L) (W 8388541 [199] L)) (M 4194271 (W 8388541 [199] L)
  L))))))) (M 262111 (M 524221 (M 524287 (W 1048573 [523] (B 1048573 U (D (M 2288287 (M 4194271 U (W 8388541
  [2017] (W 16777081 [1447] (M 16777183 (D (M 67108351 (D (M 231574141 L L)) (D (M 231574141 L L)))) (D (M
  67108351 (D L) (D L))))))) (M 3340927 (M 3405823 U (M 4194271 (D (W 16777081 [1447] (M 16777183 U (M 33554167
  (M 54493183 U (D (D (W 435945457 [7841] (W 871890913 [233,829] (M 1073733343 (W 2147466685 [281] L) L)))))) (M
  54493183 (D (W 217972729 [229] (W 435945457 [7841] (W 871890913 [233] L)))) (D (W 217972729 [229] (W 435945457
  [7841] L)))))))) (D (W 16777081 [1447] (M 16777183 (D (M 54493183 (M 67108351 (D L) (D L)) (M 67108351 (D L)
  (D L)))) (D (M 54493183 (M 67108351 L L) (M 67108351 L L)))))))) (M 3405823 (M 4194271 (D (M 13363711 U (M
  16404757 U (W 16777183 [1447] (B 16777183 U (M 33554167 (D (D (W 231574141 [113] (B 231574141 (W 463148281
  [139] (W 926296561 [233,487] (M 1073733343 L L))) (W 463148281 [139,7841] (W 636484417 [233] (B 636484417 (W
  1073733343 [149] (B 1073733343 L L)) (W 1073733343 [149,487] (B 1073733343 L L))))))))) (D (D (W 231574141
  [113,229] (B 231574141 (W 463148281 [139] L) (W 463148281 [139,7841] L))))))))))) (D (M 13363711 (W 16777183
  [1447] (B 16777183 (D (M 67108351 (D L) (D L))) (D (M 67108351 (D L) (D L))))) (M 16404757 (W 16777183 [1447]
  (B 16777183 (D (M 67108351 (D L) (D L))) (D (M 67108351 (D L) (D L))))) (W 16777183 [1447] (B 16777183 (D (W
  67108351 [1213] (B 67108351 (D L) (D L)))) (D (W 67108351 [1213] (B 67108351 L L))))))))) (M 4194271 (D (M
  13363711 (W 16777183 [1447] (B 16777183 (M 33554167 (M 54493183 (D L) (D L)) (M 54493183 (D L) (D L))) (M
  33554167 (M 54493183 (D L) (D L)) (M 54493183 (D L) (D L))))) (M 16404757 (W 16777183 [1447] (B 16777183 (W
  33554167 [131] (B 33554167 (M 54493183 (D L) (D L)) (M 54493183 (D L) (D L)))) (W 33554167 [131] (B 33554167
  (M 54493183 (D L) (D L)) (M 54493183 (D L) (D L)))))) (W 16777183 [1447] (B 16777183 (W 33554167 [131] (B
  33554167 (M 36612607 (D L) (M 54493183 (D L) (D L))) (M 36612607 (D L) (M 54493183 (D L) (D L))))) (W 33554167
  [131] (B 33554167 (M 36612607 (D L) (M 54493183 (D L) (D L))) (M 36612607 (D L) (M 54493183 (D L) L)))))))))
  (D (M 13363711 (W 16777183 [1447] (B 16777183 (D (M 54493183 L L)) (D L))) (M 16404757 (W 16777183 [1447] (B
  16777183 (W 33554365 [131] (M 54493183 L L)) (W 33554365 [131] L))) (W 16777183 [1447] (B 16777183 (W 33554365
  [131] (M 36612607 L L)) (W 33554365 [131] L))))))))))))) (W 1048573 [523] (D (M 2288287 (M 4194271 (W 8388541
  [2017] L) (W 8388541 [2017] L)) (M 3340927 (M 3405823 (M 4194271 (D (W 16777081 [1447] L)) (D L)) (M 4194271
  (D L) (D L))) (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))))))) (M 524287 (W 1048573 [523] (B
  1048573 (D (M 2288287 (M 4194271 (W 8388541 [137,2017] (D (W 33554161 [761] L))) (W 8388541 [137,2017] (D L)))
  (M 3340927 (M 3405823 (M 4194271 (W 8388541 [137] (D (W 33554161 [761] L))) (W 8388541 [137] (D (W 33554161
  [761] L)))) (M 4194271 (W 8388541 [137] (D L)) (W 8388541 [137] (D L)))) (M 3405823 (M 4194271 (W 8388541
  [137] (M 13363711 (D L) (M 16404757 (D L) (D L)))) (W 8388541 [137] (M 13363711 (D L) (M 16404757 L L)))) (M
  4194271 (W 8388541 [137] (M 13363711 L (M 16404757 L L))) (W 8388541 [137] (M 13363711 L L))))))) (D (M
  2288287 (M 4194271 (W 8388541 [137,2017] (D L)) (W 8388541 [137,2017] L)) (M 3340927 (M 3405823 (M 4194271 (W
  8388541 [137] (D L)) (W 8388541 [137] (D L))) (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))) (M 3405823
  (M 4194271 (W 8388541 [137] (M 13363711 L L)) (W 8388541 [137] L)) (M 4194271 (W 8388541 [137] L) (W 8388541
  [137] L)))))))) (W 1048573 [523] (D (M 2288287 (M 4194271 L L) (M 3340927 (M 3405823 (M 4194271 L L) (M
  4194271 L L)) (M 3405823 (M 4194271 L L) (M 4194271 L L)))))))) (D (M 524287 (W 1048447 [523] (B 1048447 (M
  1048573 (M 2096893 (M 2288287 (M 4194271 (W 8388541 [2017] L) (W 8388541 [2017] L)) (M 3340927 (M 3405823 (M
  4194271 (D L) (D L)) (M 4194271 (D L) (D L))) (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))) (M
  2288287 (M 4194271 (W 8388541 [2017] L) L) (M 3340927 (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 L L)) (M
  3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) L))))) (M 2096893 (M 2288287 (M 4194271 L L) (M 3340927 (M
  3405823 (M 4194271 L L) (M 4194271 L L)) (M 3405823 (M 4194271 L L) (M 4194271 L L)))) (M 2288287 (M 4194271 L
  L) (M 3340927 L (M 3405823 (M 4194271 L L) L))))) (M 1048573 (D (M 2288287 (M 4194271 L L) (M 3340927 L (M
  3405823 (M 4194271 L L) L)))) (D (M 2288287 (M 4194271 L L) (M 3340927 L L)))))) (W 1048447 [523] (B 1048447
  (M 2096893 (M 2288287 L (M 3340927 L L)) (M 2288287 L L)) (D L))))))) (M 208807 (M 262111 (M 524221 (M 524287
  (M 1048573 (M 1689607 U (D (M 3405823 U (M 4194271 U (M 6152191 U (W 6758431 [199] (B 6758431 U (D (W 27033721
  [113,1447] (M 33292033 (M 54493183 (W 108986365 [137] (D (M 313628113 (W 627256225 [233] L) (W 627256225 [233]
  L)))) (W 108986365 [137] (M 159860863 (D L) (M 313628113 L L)))) (W 54493183 [281] (B 54493183 (M 67108351 (W
  134216701 [137] (W 268433401 [131] (M 313628113 (M 536866807 L L) (M 536866807 L L)))) (W 134216701 [137] (W
  268433401 [131,5351] (M 313628113 L L)))) (M 67108351 (W 134216701 [137] (M 159860863 (W 319721725 [131] L) (W
  313628113 [131] (B 313628113 L L)))) (W 134216701 [137] (M 159860863 (W 319721725 [131] L) (W 313628113
  [131,5351] (B 313628113 L L))))))))))))))))) (M 1689607 (D (W 4194271 [251] (B 4194271 (M 6152191 (W 12304381
  [199] (W 16777183 [1447] (B 16777183 U (M 33554167 (M 49217527 U (D (W 196870105 [137] (M 196870111 (D (W
  787480441 [233] (M 1073733343 (W 2147466685 [7607] (M 2147483647 (D L) (D L))) (W 2147466685 [7607] L)))) (D
  (W 787480441 [233] (M 1073733343 (D L) (D L)))))))) (M 49217527 (M 98435053 (W 196870105 [137,229] (D (W
  787480417 [233] (W 1574960833 [103] L)))) (W 196870105 [137,229] (D (W 787480417 [233] L)))) (D (W 196870105
  [137,229] (M 196870111 (D (W 787480441 [233] L)) (D L))))))))) (W 12304381 [199] (W 16777183 [1447] (B
  16777183 (M 33554167 (D (W 134216665 [137] (D L))) (D (W 134216665 [137] L))) (M 33554167 (D (W 134216665
  [137] L)) (D (W 134216665 [137] L))))))) (M 6152191 (W 12304381 [199] (W 16777183 [1447] (B 16777183 (D (M
  49217527 (M 67108351 (M 98435053 L L) (M 98435053 L L)) (M 67108351 (W 134216701 [137] L) (W 134216701 [137]
  L)))) (D (M 49217527 (M 67108351 L L) (M 67108351 L L)))))) (W 12304381 [199] (W 16777183 [1447] (B 16777183
  (D (M 67108351 L L)) (D (M 67108351 L L))))))))) (D (M 3405823 (M 4194271 (M 6152191 (W 12304381 [199] (W
  16777183 [113,1447] (B 16777183 (M 33554167 (M 49217527 (D L) (D L)) (M 49217527 (D L) (D L))) (M 33554167 (M
  49217527 (D L) (D L)) (M 49217527 (D L) (D L)))))) (W 12304381 [199] (W 16777183 [113,1447] (B 16777183 (M
  33554167 (W 67108333 [281] L) (W 67108333 [281] L)) (M 33554167 (W 67108333 [281] L) (W 67108333 [281] L))))))
  (M 6152191 (W 12304381 [199] (W 16777183 [113,1447] (B 16777183 (M 33292033 L (M 49217527 L L)) (M 33292033 L
  L)))) (W 12304381 [199] (W 16777183 [113,1447] (B 16777183 (M 33292033 L L) (M 33292033 L L)))))) (M 4194271
  (M 6152191 (W 6758431 [199] (B 6758431 (D (W 16777183 [1447,2113] (B 16777183 (M 33554167 (M 49217527 L L) (M
  49217527 L L)) (M 33554167 (M 49217527 L L) L)))) (D (W 16777183 [113,1447] (B 16777183 (M 33554167 L L) (M
  33554167 L L)))))) (W 6758431 [199] (B 6758431 (D (W 16777183 [1447,2113] (B 16777183 (M 33554167 L L) (M
  33554167 L L)))) (D (W 16777183 [113,1447] (B 16777183 (M 33554167 L L) (M 33554167 L L))))))) (M 6152191 (W
  6758431 [199] (B 6758431 (D (W 16777183 [1447,2113] (B 16777183 (D L) (D L)))) (D (W 16777183 [113,1447] (B
  16777183 (M 33292033 L L) (M 33292033 L L)))))) (W 6758431 [199] (B 6758431 (D (W 16777183 [1447,2113] (B
  16777183 (D L) (D L)))) (D (W 16777183 [113,1447] (B 16777183 (M 33292033 L L) (M 33292033 L L)))))))))))) (D
  (M 1689607 (D (W 4194271 [251] (B 4194271 (M 6152191 (W 12304381 [199] L) (W 12304381 [199] L)) (M 6152191 (W
  12304381 [199] L) L)))) (D (M 3405823 (M 4194271 (M 6152191 (W 12304381 [199] L) (W 12304381 [199] L)) (M
  6152191 (W 12304381 [199] L) L)) (M 4194271 (M 6152191 (W 6758431 [199] (B 6758431 L L)) L) (M 6152191 L
  L))))))) (M 524287 (M 1048573 (M 1689607 (D (W 4194271 [251] (B 4194271 (M 6152191 (W 12304381 [137,199] (D
  L)) (W 12304381 [137,199] (D L))) (M 6152191 (W 12304381 [137,199] (D L)) (W 12304381 [137,199] L))))) (D (M
  3405823 (M 4194271 (M 6152191 (W 12304381 [137,199] (W 24608761 [113] L)) (W 12304381 [137,199] (W 24608761
  [113] L))) (M 6152191 (W 12304381 [137,199] L) (W 12304381 [137,199] L))) (M 4194271 (M 6152191 (W 6758431
  [199] (B 6758431 (W 13516861 [137] L) (W 13516861 [137] L))) (W 6758431 [199] (B 6758431 (W 13516861 [137] L)
  (W 13516861 [137] L)))) (M 6152191 (W 6758431 [199] (B 6758431 (W 13516861 [137] L) (W 13516861 [137] L))) (W
  6758431 [199] (B 6758431 (W 13516861 [137] L) (W 13516861 [137] L)))))))) (M 1689607 (D (W 4194271 [251] (B
  4194271 (M 6152191 (W 12304381 [137,199] L) (W 12304381 [137,199] L)) (M 6152191 (W 12304381 [137,199] L) (W
  12304381 [137,199] L))))) (D (M 3405823 (M 4194271 (M 6152191 (W 12304381 [137,199] L) (W 12304381 [137,199]
  L)) (M 6152191 (W 12304381 [137,199] L) (W 12304381 [137,199] L))) (M 4194271 (M 6152191 (W 6758431 [199] (B
  6758431 L (W 13516861 [137] L))) (W 6758431 [199] (B 6758431 L L))) (M 6152191 (W 6758431 [199] (B 6758431 L
  L)) L)))))) (D (M 1689607 (D L) (D L))))) (D (M 524287 (M 1048447 (M 1048573 (M 1689607 (M 2096893 (W 4193785
  [251] (M 4194271 (M 6152191 L L) (M 6152191 L L))) (W 4193785 [251] L)) (M 2096893 (M 3405823 (M 4194271 (M
  6152191 L L) (M 6152191 L L)) (M 4194271 (M 6152191 L L) L)) (M 3405823 (M 4194271 L L) (M 4194271 L L)))) (M
  1689607 (M 2096893 (W 4193785 [251] L) (W 4193785 [251] L)) (M 2096893 (M 3405823 (M 4194271 L L) L) (M
  3405823 L L)))) (M 1048573 (M 1689607 (D L) (D L)) (M 1689607 (D L) (D L)))) (M 1048447 (M 1689607 (M 2096893
  (W 4193785 [251] L) L) (M 2096893 (M 3405823 L L) L)) (M 1689607 (D L) (D L)))))) (M 262111 (M 524221 (M
  524287 (W 699007 [149] (B 699007 (M 1048573 (W 2097145 [173] (M 3405823 (M 4194271 (M 6152191 (D L) (D L)) (M
  6152191 L L)) (M 4194271 (M 6152191 L L) (M 6152191 L L)))) (W 2097145 [173] (M 3405823 (M 4194271 (M 6152191
  L L) (M 6152191 L L)) (M 4194271 (M 6152191 L L) L)))) (W 1048573 [523] (B 1048573 (M 1689607 (M 3340927 (W
  4194271 [251] (B 4194271 (M 6152191 L L) L)) (W 4194271 [251] (B 4194271 (M 6152191 L L) (M 6152191 L L)))) (M
  2288287 (M 4194271 (W 6152191 [2017] (B 6152191 L L)) L) (M 3340927 (M 3405823 (M 4194271 (M 6152191 L L) (M
  6152191 L L)) (M 4194271 L L)) (M 3405823 (M 4194271 (M 6152191 L L) (M 6152191 L L)) (M 4194271 (M 6152191 L
  L) L))))) (M 1689607 (M 3340927 L (W 4194271 [251] (B 4194271 L L))) (M 2288287 (M 4194271 L L) (M 3340927 L
  (M 3405823 (M 4194271 L L) (M 4194271 L L))))))))) (W 699007 [149] (B 699007 (D (W 2796025 [173] L)) (W
  1398013 [523] (M 1689607 (M 3340927 L L) (M 2288287 L (M 3340927 L L))))))) (M 524287 (W 699007 [149] (B
  699007 (M 1048573 (W 2097145 [173] (M 3405823 (M 4194271 L L) L)) (W 2097145 [173] (M 3405823 L L))) (W
  1048573 [523] (B 1048573 (M 1689607 (M 3340927 L L) (M 2288287 (M 4194271 L L) (M 3340927 L L))) (M 1689607 (M
  3340927 L L) (M 2288287 (M 4194271 L L) (M 3340927 L L))))))) (W 699007 [149] (B 699007 (D (W 2796025 [173]
  L)) (W 1398013 [523] (M 1689607 (M 3340927 L L) (M 2288287 L L))))))) (D (M 524287 (W 699007 [149] (B 699007
  (M 1048447 (M 1048573 (W 2096893 [173] (B 2096893 (M 3405823 L L) (M 3405823 L L))) (W 2096893 [173] (B
  2096893 L L))) (M 1048573 (W 2097145 [173] L) (W 2097145 [173] L))) (W 1048447 [523] (B 1048447 (M 1048573 (M
  1689607 (M 2096893 (M 3340927 L L) L) (M 2096893 (M 2288287 L L) L)) (M 1689607 (M 2096893 L L) (M 2096893 L
  L))) (M 1048573 (M 1689607 (M 3340927 L L) (M 2288287 L L)) (M 1689607 L (M 2288287 L L))))))) (W 699007 [149]
  (B 699007 (M 1048447 (W 2096893 [173] L) (W 2096893 [173] L)) (W 1048447 [523] (B 1048447 (M 1689607 L L) (M
  1689607 L L)))))))))) (M 190753 (M 208807 (M 262111 (M 524221 (M 524287 (M 1048573 (D (M 3405823 (W 6811645
  [199] L) (W 6811645 [199] L))) (D (M 3405823 (W 6811645 [199] L) (W 6811645 [199] L)))) (D (D (M 3405823 L
  L)))) (M 524287 (M 1048573 (D (M 3405823 (W 6811645 [199] L) L)) (D (M 3405823 L L))) (D (D L)))) (D (M 524287
  (M 1048447 (M 1048573 (M 2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 (D L) (D L))))) (M
  262111 (M 524221 (M 524287 (W 1048573 [523] (B 1048573 (D (M 2288287 L L)) (D L))) (W 1048573 [523] (D L))) (M
  524287 (W 1048573 [523] (B 1048573 (D L) (D L))) (W 1048573 [523] (D L)))) (D (M 524287 (W 1048447 [523] (B
  1048447 (M 1048573 (M 2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L)))) (W 1048447 [523] (B 1048447 L
  L)))))) (M 208807 (M 262111 (M 524221 (M 524287 (M 1048573 (M 1689607 (D L) (D L)) (M 1689607 (D L) (D L))) (D
  (M 1689607 L L))) (M 524287 (M 1048573 (M 1689607 L L) (M 1689607 L L)) (D (M 1689607 L L)))) (D (M 524287 (M
  1048447 (M 1048573 (M 1689607 L L) (M 1689607 L L)) (M 1048573 (M 1689607 L L) (M 1689607 L L))) (M 1048447 L
  L)))) (M 262111 (M 524221 (M 524287 (W 699007 [149] (B 699007 (M 1048573 (W 2097145 [173] L) (W 2097145 [173]
  L)) (W 1048573 [523] (B 1048573 (M 1689607 L L) (M 1689607 L L))))) (W 699007 [149] (B 699007 (D L) (W 1398013
  [523] L)))) (M 524287 (W 699007 [149] (B 699007 (M 1048573 (W 2097145 [173] L) (W 2097145 [173] L)) (W 1048573
  [523] (B 1048573 (M 1689607 L L) (M 1689607 L L))))) (W 699007 [149] (B 699007 (D L) (W 1398013 [523] L)))))
  (D (M 524287 (W 699007 [149] (B 699007 (M 1048447 L L) (W 1048447 [523] (B 1048447 L L)))) (W 699007 [149] (B
  699007 (M 1048447 L L) (W 1048447 [523] (B 1048447 L L))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_27 : chk 17 c_27 [8191,1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [52201,19423,16381,6007,5503,1213,1117,151,103,37,23,3] 52201 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_28 : T :=
  D (M 19423 (D (D (M 131071 (M 155383 (M 190753 (D L) (D L)) (M 190753 L L)) (M 155383 (M 190753 L L) L)))) (D
  (M 52201 (D L) (D L))))
set_option maxHeartbeats 20000000 in
theorem hc_28 : chk 17 c_28 [1663,751,607,127,47,43,19,13,11,7,5,17,31,61] [8191,6007,5503,1213,1117,151,103,37,23,3] 8191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_29 : T :=
  M 3301 (M 5503 (M 6007 (M 8191 U (D (M 19423 (M 26407 (M 52813 U (D (M 131071 U (M 155383 U (D (M 524287 (M
  1048573 (D (D (D (M 13520383 (D L) L)))) (D (D (D L)))) (D (D (D L))))))))) (D (D (M 131071 (M 155383 (D (M
  524287 (D L) L)) (D (M 524287 L L))) (M 155383 (D (M 524287 L L)) (D L)))))) (M 26407 (M 52813 (D (M 131071 (D
  (D L)) (D (D L)))) (D (M 131071 (D (D L)) (D L)))) (D (D (M 131071 (D L) L))))))) (M 8191 (M 16381 (M 19423 (M
  26407 U (W 52813 [181] (D (M 131071 (M 155383 (D (M 524287 (M 1048573 (W 2097145 [233,701] (M 4194271 L L)) (W
  2097145 [233,701] L)) (D (W 2097145 [233,701] L)))) (D (M 524287 (M 1048573 (W 2097145 [233,701] L) (W 2097145
  [233,701] L)) (D L)))) (M 155383 (D (M 524287 (D L) (D L))) (D (M 524287 (D L) (D L)))))))) (M 26407 (W 52813
  [181] (B 52813 (D (M 131071 (D (D (M 524287 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (D (W 2097145
  [233] L))))) (D (D (M 524287 (D L) (D L)))))) (D (M 131071 (D (D L)) (D (D L)))))) (W 52813 [181] (D (M 131071
  (D L) (D L)))))) (M 19423 (M 26407 (M 52813 (D (M 131071 (M 155383 (M 262111 (M 524221 (M 524287 (M 1048573 (D
  (M 4194271 L L)) (D (M 4194271 L L))) (D (D L))) (M 524287 (M 1048573 (D L) (D L)) (D (D L)))) (D (M 524287 (M
  1048447 (M 1048573 (M 2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 (D L) L)))) (M 262111
  (M 524221 (M 524287 (M 1048573 (D L) (D L)) (D L)) (M 524287 (M 1048573 (D L) (D L)) (D L))) (D (M 524287 (M
  1048447 L L) (M 1048447 L L))))) (M 155383 (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))
  (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D
  L))) (D L))))) (D (M 131071 (M 155383 (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (D
  L)) (M 262111 (D L) (D L))) (M 155383 (M 262111 (D L) (D L)) (M 262111 (D L) (D L)))))) (D (D (M 131071 (M
  155383 (M 262111 L L) (M 262111 L L)) (M 155383 (M 262111 L L) (M 262111 L L)))))) (M 26407 (M 52813 (D (M
  131071 (M 262111 L L) (M 262111 L L))) (D (M 131071 (M 262111 L L) (M 262111 L L)))) (D (D L))))) (D (M 19423
  (M 26407 (M 52813 (D L) (D L)) (D (D L))) (M 26407 (M 52813 (D L) (D L)) (D L)))))) (M 6007 (M 8191 (M 16381
  (M 19423 (M 26407 (W 52813 [181] (B 52813 U (D (M 131071 U (M 155383 U (D (W 524287 [359] (B 524287 (M 1048573
  U (W 2097145 [233] (M 2271001 (M 4542001 U (D (M 16777183 (M 33548287 (W 49209343 [2693] (B 49209343 (W
  98418685 [179,397] (D (D (W 636452863 [233] (B 636452863 (W 1272905725 [1483] L) (W 1272905725 [1483] L))))))
  (W 98418685 [179,397] (D (M 233347921 (D L) (D L)))))) (W 49209343 [2693] (B 49209343 (W 98418685 [179] (W
  196837369 [1381] (D L))) (W 98418685 [179] (W 196837369 [1381] L))))) (M 33548287 (W 49209343 [2693] (B
  49209343 (W 98418685 [179,397] (D L)) (W 98418685 [179,397] (D L)))) (W 49209343 [2693] (B 49209343 (W
  98418685 [179] (W 196837369 [1381] L)) (W 98418685 [179] (W 196837369 [1381] L)))))))) (D (M 6681511 (D (M
  13520383 (M 16777183 (M 33548287 (M 49209343 (W 98418685 [397] L) (W 98418685 [397] L)) (M 49209343 (D L) L))
  (M 33548287 (M 49209343 L L) (M 49209343 L L))) (M 16777183 (M 33548287 (M 49209343 L L) (M 49209343 L L)) (M
  33548287 (M 49209343 L L) L)))) (M 9084007 (M 16777183 (M 18168013 (M 33548287 (W 49209343 [2693] (B 49209343
  L L)) (W 49209343 [2693] (B 49209343 L L))) (M 33548287 (W 49209343 [2693] (B 49209343 L L)) (W 49209343
  [2693] (B 49209343 L L)))) (M 18168013 (M 33548287 (W 49209343 [2693] (B 49209343 L L)) (W 49209343 [2693] (B
  49209343 L L))) (M 33548287 L L))) (M 13520383 (M 16777183 (M 26726047 (M 33548287 (M 49209343 L L) (M
  49209343 L L)) (M 33548287 (W 49209343 [2693] (B 49209343 L L)) (W 49209343 [2693] (B 49209343 L L)))) (M
  26726047 (M 33548287 L L) (M 33548287 (W 49209343 [2693] (B 49209343 L L)) L))) (M 16777183 (M 26726047 (M
  33548287 L L) (M 33548287 L L)) (M 26726047 L (M 33548287 L L)))))))))) (D (W 2097145 [233] (M 2271001 (M
  4542001 (D L) (D L)) (D (M 6681511 L L))))))))))))) (W 52813 [181] (D (M 131071 (M 155383 (D (W 524287 [359]
  (B 524287 (D L) (D L)))) (D (W 524287 [359] (B 524287 (D L) L)))) (M 155383 (D (W 524287 [359] (B 524287 L
  L))) (D (W 524287 [359] (B 524287 L L)))))))) (M 26407 (W 52201 [181] (B 52201 (M 52813 (D (M 131071 (D (W
  524281 [179] (M 524287 (M 1048573 (W 2097145 [233] (M 4194271 L L)) (W 2097145 [233] (M 4194271 L L))) (D (W
  2097145 [233] L))))) (D (W 524281 [179] (M 524287 (D L) (D L)))))) (D (M 131071 (D (W 524281 [179] L)) (D (W
  524281 [179] L))))) (M 52813 (D (M 131071 (M 208807 (D (M 524287 (D L) (D L))) (D (W 524287 [359] (B 524287 (W
  1048573 [523] L) (W 1048573 [523] L))))) (M 208807 (D L) (D L)))) (D (M 131071 (M 208807 (D L) (D L)) (M
  208807 (D L) (D L))))))) (W 52201 [181] (B 52201 (D (M 131071 (D L) (D L))) (D (M 131071 (M 208807 L L) (M
  208807 L L))))))) (M 19423 (M 26407 (M 52813 (D (M 131071 (M 155383 (M 262111 (W 524221 [359] (B 524221 (M
  524287 (D L) (D L)) (M 524287 (D L) (D L)))) (W 524221 [359] L)) (M 262111 (W 524221 [359] L) (W 524221 [359]
  L))) (M 155383 (M 262111 (W 524221 [359] L) (W 524221 [359] L)) (M 262111 (W 524221 [359] L) (W 524221 [359]
  L))))) (D (M 131071 (M 155383 (M 262111 (W 524221 [359] L) (W 524221 [359] L)) (M 262111 (W 524221 [359] L) (W
  524221 [359] L))) (M 155383 (M 262111 (W 524221 [359] L) L) (M 262111 L L))))) (D (D (M 131071 (M 155383 (M
  262111 L L) (M 262111 L L)) (M 155383 L L))))) (M 26407 (M 52201 (M 52813 (D (M 131071 (M 262111 L L) (M
  262111 L L))) (D (M 131071 (M 262111 L L) L))) (M 52813 (D (M 131071 (M 208807 L L) (M 208807 L L))) (D (M
  131071 (M 208807 L L) L)))) (M 52201 (D L) (D L))))) (D (M 19423 (M 26407 (M 52813 (D L) (D L)) (D (D L))) (M
  26407 (M 52201 L L) (M 52201 L L))))) (M 8191 (M 16381 (M 19423 (M 26407 (W 52813 [181] (B 52813 (D L) (D L)))
  (W 52813 [181] (D L))) (M 26407 (W 52201 [181] (B 52201 (M 52813 (D L) (D L)) (M 52813 (D L) (D L)))) (W 52201
  [181] (B 52201 L (D L))))) (M 19423 (M 26407 (M 52813 (D L) (D L)) (D L)) (M 26407 (M 52201 L L) (M 52201 L
  L)))) (D (M 19423 (M 26407 (D L) (D L)) (M 26407 (M 52201 L L) (M 52201 L L))))))) (M 5503 (M 6007 (M 8191 (M
  16381 (M 19423 (W 38845 [181] (D (M 131071 L L))) (W 38845 [181] (M 63127 (D L) (D L)))) (M 19423 (D (D L)) (D
  (M 63127 L L)))) (D (M 19423 (D (D L)) (D L)))) (M 8191 (M 16381 (M 19423 (W 38845 [181] (D L)) (W 38845 [181]
  (M 63127 L L))) (M 19423 (D (D L)) (D L))) (D (M 19423 (D L) (D L))))) (M 6007 (M 8191 (M 16381 (M 19423 (W
  38845 [181] (M 71551 L L)) (W 38845 [181] (M 52201 L L))) (M 19423 (D (M 71551 L L)) (D L))) (D (M 19423 (D L)
  (D L)))) (M 8191 (M 16381 (M 19423 (W 38845 [181] L) (W 38845 [181] L)) (M 19423 (D L) (D L))) (D (M 19423 (D
  L) L)))))
set_option maxHeartbeats 20000000 in
theorem hc_29 : chk 17 c_29 [751,607,127,47,43,19,13,11,7,5,17,31,61] [1663,1213,1117,151,103,37,23,3] 1663 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_30 : T :=
  M 1117 (M 1213 (D (D (M 8191 (M 16381 (D (W 65521 [181] (D L))) (D (D L))) (D (D (D L)))))) (D (D (M 8191 (D
  L) (D L))))) (M 1213 (M 1663 (D (M 5503 (M 8191 (M 16381 (D (W 65521 [181] L)) (D (D L))) (D (D L))) (M 8191
  (M 16381 (D (W 65521 [181] L)) (D L)) (D (D L))))) (M 3301 (M 5503 (M 8191 (M 16381 (M 26407 L L) (M 26407 L
  L)) (D L)) (M 8191 (M 16381 (M 26407 L L) (M 26407 L L)) (D L))) (M 5503 (M 8191 (M 16381 (D L) (D L)) (D L))
  (M 8191 (D L) (D L))))) (M 1663 (D (M 5503 (M 8191 (D L) (D L)) (M 8191 (D L) (D L)))) (M 3301 (M 5503 (M 8191
  (D L) L) (M 8191 (D L) L)) (M 5503 (M 8191 (D L) L) (M 8191 (D L) L)))))
set_option maxHeartbeats 20000000 in
theorem hc_30 : chk 17 c_30 [607,127,47,43,19,13,11,7,5,17,31,61] [751,151,103,37,23,3] 751 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_31 : T :=
  M 751 (M 1117 (D (D (M 6007 (M 8191 (D L) (D L)) (M 8191 (D L) L)))) (M 1663 (D (M 5503 (M 6007 (M 8191 (D L)
  (D L)) (M 8191 (D L) (D L))) (M 6007 (M 8191 (D L) (D L)) (M 8191 (D L) L)))) (M 3301 (M 5503 (M 6007 (M 8191
  (D L) L) (M 8191 L L)) (M 6007 (M 8191 L L) L)) (M 5503 (M 6007 (M 8191 (D L) L) (M 8191 L L)) (M 6007 (M 8191
  L L) L))))) (M 1117 (D (M 3571 (D L) (D L))) (M 1663 (D (M 3571 (M 5503 L L) (M 5503 L L))) (M 3301 (M 3571 L
  L) (M 3571 L (M 5503 L L)))))
set_option maxHeartbeats 20000000 in
theorem hc_31 : chk 17 c_31 [127,47,43,19,13,11,7,5,17,31,61] [607,151,103,37,23,3] 607 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_32 : T :=
  M 151 (D (D (M 751 (M 1117 (D (D L)) (M 1663 (D (M 4831 L L)) (D L))) (M 1117 (D (D L)) (M 1663 (D L) (D
  L)))))) (D (D (M 607 (M 751 (M 1117 (M 1213 (D L) (D L)) (M 1213 (M 1663 (D L) L) (M 1663 L L))) (M 1117 L (M
  1213 (M 1663 L L) L))) (M 751 (M 1117 L (M 1663 L L)) (M 1117 L L)))))
set_option maxHeartbeats 20000000 in
theorem hc_32 : chk 17 c_32 [47,43,19,13,11,7,5,17,31,61] [127,103,37,23,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_33 : T :=
  D (M 103 (M 113 (M 127 (D (D (M 823 (D (D L)) (D (D L))))) (D (D (M 823 L L)))) (M 127 (M 151 (M 191 (D (D (M
  823 (D (D (M 4831 (M 5503 (M 8191 (M 9661 (M 16381 L L) (M 16381 L L)) (M 9661 L L)) (M 8191 (M 9661 (M 16381
  L L) L) L)) (M 5503 (M 8191 (D L) L) (M 8191 L L))))) (D (D (M 4831 L L)))))) (M 257 (D (M 823 (D (D (M 4111 L
  L))) (D (D L)))) (M 383 (D (M 823 (M 1531 (M 3061 (M 4831 L L) (M 4831 L L)) (D L)) (M 1531 (D L) (D L)))) (M
  617 (D (D L)) (M 761 (M 823 (D (D L)) (D (D L))) (M 823 (M 1031 (D L) (M 1523 (D L) (M 1811 L (M 2063 L L))))
  (M 1031 (D L) (M 1523 (D L) (M 1811 L L))))))))) (M 191 (D (M 607 (M 823 (M 1213 (D L) (D L)) (M 1213 (D L) (D
  L))) (M 823 (D L) (D L)))) (M 227 (D (M 823 (M 907 (D L) (D L)) (M 907 (D L) (D L)))) (M 257 (D (M 607 (M 823
  (M 1213 (D L) (D L)) (M 1213 (D L) (D L))) (M 823 (D L) (D L)))) (M 383 (M 607 (M 823 (M 1213 (M 1531 (D L) (D
  L)) (M 1531 (D L) L)) (M 1213 (M 1531 L L) (M 1531 L L))) (M 823 (M 1531 L L) (M 1531 L L))) (M 607 (M 617 (M
  1213 L L) (M 761 (M 823 (M 1213 L L) (M 1213 L L)) (M 823 (M 1031 (M 1213 L L) (M 1213 (M 1523 L L) L)) (M
  1031 L (M 1213 L L))))) (M 617 (D L) (M 761 (M 823 (D L) (D L)) (M 823 (M 911 (D L) (M 1031 L L)) (M 911 L (M
  1031 L L))))))))))) (M 151 (M 191 (D (D (M 823 (D L) (D L)))) (M 257 (D (M 823 (D L) L)) (M 383 (D (M 823 (M
  1531 L L) (M 1531 L L))) (M 617 (D L) (M 823 L L))))) (M 191 (D (M 607 (M 823 L L) (M 823 L L))) (M 227 (D (M
  823 L L)) (M 257 (D (M 607 L L)) (M 383 (M 607 (M 823 L L) L) (M 607 L L)))))))) (M 113 (M 127 (D (D (D L)))
  (D (D L))) (M 127 (M 151 (M 191 (D (D (M 1117 L L))) (M 257 (D (D L)) (M 311 (D (D L)) (M 383 (D (M 1117 L L))
  (M 761 L (M 1031 L L)))))) (M 191 (D (M 607 (M 1117 L L) (M 1117 L L))) (M 227 (D (D L)) (M 257 (D (M 607 (D
  L) L)) (M 311 (M 607 L L) (M 383 (M 607 (M 1117 L L) (M 1117 L L)) (M 607 L L))))))) (M 151 (M 191 (D (D L))
  (M 257 (D L) (M 311 (D L) (M 383 (D L) (D L))))) (M 191 (D (M 607 L L)) (M 227 (D L) (M 257 (D L) (M 311 (M
  607 L L) (M 383 (M 607 L L) L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_33 : chk 17 c_33 [43,19,13,11,7,5,17,31,61] [47,37,23,3] 47 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_34 : T :=
  M 47 (D (M 103 (M 127 (M 151 (D (D (M 751 (M 823 (D (D L)) (D L)) (M 823 (M 1033 (D L) (D L)) (M 1033 (D L) (D
  L)))))) (D (D (M 607 (M 751 (M 823 (M 1213 L L) (M 1213 L L)) (M 823 (M 1033 L L) (M 1033 L L))) (M 751 (M 823
  (D L) (D L)) (M 823 (M 1033 L L) L)))))) (M 151 (D (D (M 751 L L))) (D (D L)))) (M 127 (M 151 (D (M 571 (M 751
  L L) (M 751 L L))) (D (M 571 L L))) (M 151 (D (M 571 L L)) (D (M 571 L L)))))) (D (M 103 (M 113 (M 127 (D (D
  L)) (D (D L))) (M 127 (M 131 (M 151 (D (M 523 (M 823 L L) L)) (D (M 523 L L))) (M 151 (M 191 (D (D L)) (M 263
  (D L) (M 383 (D L) (M 617 L L)))) (M 191 (D (M 607 L L)) (M 227 (D L) (M 263 (D L) (M 383 (M 607 L L) L))))))
  (M 131 (M 151 (D (M 523 L L)) (D L)) (M 151 (M 191 (D L) (M 263 (D L) (M 383 L L))) (M 191 (D L) (M 227 (D L)
  (M 263 L L))))))) (M 113 (M 127 (D (D L)) (D L)) (M 127 (M 131 (M 151 (D (M 523 L L)) (D L)) (M 151 (M 191 (D
  (M 571 L L)) (M 263 (D L) (M 311 (D L) (M 383 L L)))) (M 191 (D L) (M 227 (D L) (M 263 (D L) (M 311 L L))))))
  (M 131 (M 151 (D L) (D L)) (M 151 (M 191 (D L) (M 263 L L)) (M 191 (D L) (M 227 L L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_34 : chk 17 c_34 [19,13,11,7,5,17,31,61] [43,37,23,3] 43 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_35 : T :=
  M 23 (M 43 (M 79 (M 103 (M 127 (M 157 (M 313 (M 367 U (D (M 823 (M 1471 U (M 2503 (D (M 5503 U (M 8191 U (M
  15823 (M 20023 (D (D (M 126583 U (M 131071 U (M 160183 U (D (M 524287 U (D (M 1685503 (M 2562943 (D (D (W
  20503537 [113] (W 41007073 [2357] L)))) (M 5085841 (D (D L)) (D (W 20343361 [113] L)))) (M 2562943 (D (D (W
  20503537 [113] L))) (M 5085841 (D L) (D L)))))))))))) (D (D (M 126583 (M 131071 (D (D L)) (D (D L))) (M 131071
  (D (D L)) (D L)))))) (M 20023 (D (D (M 94207 (M 131071 (M 160183 (M 283111 (M 524287 L L) (M 524287 L L)) (M
  283111 (M 524287 L L) (M 524287 L L))) (M 160183 (M 283111 L (M 524287 L L)) (M 283111 L L))) (M 131071 (M
  160183 (M 283111 (M 524287 L L) (M 524287 L L)) (M 283111 L L)) (M 160183 (M 283111 L L) (M 283111 L L))))))
  (D (D (M 94207 (M 131071 (D L) (D L)) (M 131071 (D L) L))))))))) (D (M 5503 (M 8191 (M 16381 (D (W 40063 [181]
  (B 40063 (D (M 94207 (M 131071 (D L) (D L)) (M 131071 (D L) L))) (W 80125 [107] (M 94207 (M 131071 (D L) L) (M
  115183 L L)))))) (D (M 40063 (D (M 94207 L L)) (W 80125 [107] L)))) (D (D (M 40063 (D L) (W 80125 [107] L)))))
  (M 8191 (M 15823 (M 16381 (D (W 40063 [181] (B 40063 (D L) (W 80125 [107] L)))) (D (M 40063 (D L) (W 80125
  [107] L)))) (M 16381 (D (W 40063 [181] (B 40063 (D L) (W 80125 [107] L)))) (D (M 40063 (D L) (W 80125 [107]
  L))))) (M 15823 (D L) (D L))))))) (M 1471 (M 2503 (D (M 5503 (M 8191 (M 13183 (M 16381 (M 20023 (W 40045 [181]
  (W 80089 [103] (W 131071 [263] (B 131071 L L)))) (W 40045 [181] (W 80089 [103] L))) (M 20023 (D (W 80089 [103]
  L)) (D (W 80089 [103] L)))) (M 16381 (M 20023 (M 26161 (W 52321 [103,181] (B 52321 (D L) (D L))) (W 52321
  [103,181] (D L))) (M 26161 (W 52321 [103,181] (B 52321 (D L) (D L))) (W 52321 [103,181] (D L)))) (M 20023 (M
  26161 (W 52321 [103] (B 52321 (D L) (D L))) (W 52321 [103] (D L))) (M 26161 (W 52321 [103] L) (W 52321 [103]
  L))))) (M 13183 (M 20023 (D (W 80089 [103] L)) (D L)) (M 20023 (M 26161 (W 52321 [103] L) (W 52321 [103] L))
  (M 26161 (W 52321 [103] L) (W 52321 [103] L))))) (M 8191 (M 13183 (M 16381 (M 20023 (W 40045 [181] (W 80089
  [103] L)) (W 40045 [181] (W 80089 [103] L))) (M 20023 (D L) (D L))) (M 16381 (M 20023 (M 26161 (W 52321
  [103,181] L) (W 52321 [103,181] L)) (M 26161 (W 52321 [103,181] L) (W 52321 [103,181] L))) (M 20023 (M 26161
  (W 52321 [103] L) (W 52321 [103] L)) (M 26161 (W 52321 [103] L) (W 52321 [103] L))))) (M 13183 (M 20023 (D L)
  (D L)) (M 20023 (M 26161 L L) (M 26161 L L)))))) (D (M 5503 (M 8191 (M 13183 (M 16381 (D L) (D L)) (M 16381 (M
  26161 L L) (M 26161 L L))) (M 13183 (D L) (M 26161 L L))) (M 8191 (M 13183 (M 16381 (D L) (D L)) (M 16381 (M
  26161 L L) (M 26161 L L))) (M 13183 (D L) (M 26161 L L)))))) (M 2503 (D (M 5503 (M 8191 (M 13183 (M 16381 (M
  20023 L L) (M 20023 L L)) (M 16381 (M 20023 L L) L)) (M 13183 L L)) (M 8191 (M 13183 (M 15823 L L) (M 15823 L
  L)) (M 13183 L L)))) (D (M 5503 (M 8191 (M 13183 L L) (M 13183 L L)) (M 8191 (M 13183 L L) L)))))))) (M 367 (M
  733 (M 823 U (D (D (M 5023 (M 5503 (M 8191 (M 13183 (M 16381 (D (W 65521 [181] (W 131041 [263] L))) (D (D L)))
  (M 16381 (M 26161 (W 52321 [181] (B 52321 (D L) (D L))) (W 52321 [181] (D L))) (M 26161 (D L) (D L)))) (M
  13183 (D (D L)) (M 26161 (D L) (D L)))) (M 8191 (M 13183 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (M
  26161 (W 52321 [181] L) (W 52321 [181] L)) (M 26161 (D L) (D L)))) (M 13183 (D L) (M 26161 L L)))) (M 5503 (M
  8191 (M 13183 (M 16381 (D (W 39877 [181] (B 39877 L (D L)))) (D (M 39877 L L))) (M 16381 (M 26161 (W 52321
  [181] L) (M 32341 L (W 39877 [181] (B 39877 L L)))) (M 26161 (D L) (M 32341 L L)))) (M 13183 (D L) (M 26161 L
  L))) (M 8191 (M 13183 (M 16381 (D L) (D L)) (M 16381 (M 26161 L L) (M 26161 L L))) (M 13183 (D L) (M 26161 L
  L)))))))) (M 823 (D (D (M 5023 (M 5503 (M 8191 (M 11743 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (D
  (W 65521 [181] L)) (D (D L)))) (M 11743 (D (D L)) (D L))) (M 8191 (M 11743 (M 16381 (D L) (D L)) (M 16381 (D
  L) (D L))) (M 11743 (D L) (D L)))) (M 5503 (M 8191 (M 11743 (M 16381 (D L) (D L)) (M 16381 (D L) (D L))) (M
  11743 (D L) (D L))) (M 8191 (M 11743 (M 16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 11743 (D L) (D L)))))))
  (D (D (M 5023 (M 5503 (M 8191 (M 11743 L L) L) (M 8191 (M 11743 L L) L)) (M 5503 (M 8191 (M 11743 L L) L) (M
  8191 L L))))))) (D (M 823 (M 1471 (D (M 5023 L L)) (D (M 5023 L L))) (M 1471 (D (M 5023 L L)) (D L)))))) (D (M
  367 (M 631 (M 733 (M 823 (D (D L)) (D (D L))) (M 823 (D (D L)) (D (D L)))) (M 733 (M 823 (D (D L)) (D (D L)))
  (M 823 (D (D L)) (D L)))) (M 631 (M 823 (M 1471 (D L) (D L)) (M 1471 (D L) L)) (M 823 (M 1471 (D L) L) (M 1471
  L L)))))) (M 157 (M 313 (M 367 (M 733 (M 823 (D (M 2503 (D L) (D L))) (D (M 2503 L L))) (M 823 (D (M 2503 L
  L)) (D (M 2503 L L)))) (D (M 823 (M 1471 (M 2503 L L) L) (M 1471 L L)))) (M 367 (M 733 (M 823 (D L) (D L)) (M
  823 (D L) (D L))) (D (M 823 (M 1471 L L) (M 1471 L L))))) (D (M 367 (M 631 (M 733 (M 823 (D L) (D L)) (M 823
  (D L) L)) (M 733 (M 823 (D L) L) L)) (M 631 (M 823 L L) L))))) (M 127 (M 157 (M 313 (M 367 (M 733 (M 1117 (D
  L) (M 1663 (M 2503 L L) (M 2503 L L))) (M 1117 (D L) (M 1663 (M 2503 L L) L))) (D (M 1117 (M 1471 L L) (M 1471
  L L)))) (M 367 (M 733 (M 1117 (D L) (M 1663 L L)) (M 1117 L (M 1663 L L))) (D (M 1117 L L)))) (D (M 367 (M 631
  (M 733 (M 1117 L L) (M 1117 L L)) (M 733 (M 1117 L L) (M 1117 L L))) (M 631 (M 1117 L L) (M 1117 L L))))) (M
  157 (M 313 (M 367 (D L) (D L)) (M 367 (D L) (D L))) (D (M 367 (M 631 L L) (M 631 L L)))))) (M 103 (M 127 (M
  229 (M 457 (M 823 L L) (M 823 L L)) (M 367 (D L) (D L))) (M 229 (D L) (M 367 (D L) (D L)))) (M 127 (M 229 (D
  L) (M 367 (D L) (D L))) (M 229 (D L) (M 367 L L))))) (M 79 (M 103 (M 127 (M 157 (M 313 (M 367 (D L) (D L)) (M
  367 (D L) (D L))) (D (M 367 (M 631 L L) (M 631 L L)))) (M 157 (M 313 (M 367 (D L) (D L)) (M 367 L L)) (D L)))
  (M 127 (M 157 (M 313 (M 367 (M 571 L L) (M 571 L L)) (M 367 (M 571 L L) (M 571 L L))) (D (M 367 L L))) (M 157
  (D L) (D L)))) (M 103 (M 109 (M 127 (D (M 367 L L)) (D L)) (M 127 (M 229 (D L) (M 367 L L)) (M 229 L L))) (M
  109 (M 127 (D (M 367 L L)) (D L)) (M 127 (M 229 (D L) (M 367 L L)) (M 229 L L)))))) (M 29 (M 43 (D (M 103 (M
  127 (D (M 463 L L)) (D L)) (M 127 (D (M 463 L L)) (D L)))) (D (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D
  L))))) (M 43 (M 47 (M 79 (M 103 (M 127 (M 157 (M 313 (D L) (D L)) (D (D L))) (M 157 (M 313 (D L) (D L)) (D
  L))) (M 127 (M 157 (M 313 (D L) (D L)) (D (D L))) (M 157 (D L) (D L)))) (M 103 (M 127 (D (D L)) (D L)) (M 127
  (D (D L)) (D L)))) (M 59 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 79 (M 103 (M 127 (M 157 (M 191 (M
  313 (D L) (D L)) (M 257 (M 313 L L) (M 313 (M 383 L L) L))) (M 191 (D L) (M 257 L (M 383 L L)))) (M 157 (M 191
  (M 313 L L) (M 257 L L)) (M 191 (D L) (M 257 L L)))) (M 127 (M 157 (M 191 (M 313 L L) (M 257 L L)) (M 191 (D
  L) (M 257 L L))) (M 157 (M 191 (M 313 L L) L) (M 191 L L)))) (M 103 (M 127 (M 191 (D L) (M 239 L L)) (M 191 L
  L)) (M 127 (M 191 (D L) L) (M 191 L L)))))) (M 47 (M 79 (M 103 (M 127 (M 157 (D L) (D L)) (M 157 (D L) (D L)))
  (M 127 (M 157 (D L) (D L)) (M 157 (D L) (D L)))) (M 103 (M 109 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 109
  (M 127 (D L) (D L)) (M 127 (D L) (D L))))) (M 59 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M 79 (M 103 (M 127
  (M 131 (M 157 (D L) (D L)) (M 157 (M 191 (M 313 L L) (M 263 L L)) (M 191 (D L) L))) (M 131 L (M 157 L L))) (M
  127 (M 131 (M 157 (D L) L) (M 157 (M 191 L L) (M 191 L L))) (M 131 L L))) (M 103 (M 109 (M 127 (M 191 L L) L)
  (M 127 (M 131 (D L) (M 191 L L)) L)) (M 109 L (M 127 (M 131 (D L) (M 191 L L)) L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_35 : chk 17 c_35 [13,11,7,5,17,31,61] [19,3] 19 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_36 : T :=
  M 19 (M 23 (M 37 (M 43 (M 73 (M 127 (M 223 (M 367 (M 733 (D (M 1783 (D L) (D L))) (D (M 1783 L L))) (D (D L)))
  (M 367 (M 601 (M 733 (M 1201 (D L) L) (M 1201 L L)) (M 733 (M 1021 (D L) (M 1777 L L)) (M 1021 L (M 1777 L
  L)))) (M 601 (D L) (M 643 (D L) (M 1021 L L))))) (M 223 (M 367 (D L) (D L)) (M 367 (M 601 L L) (M 601 L L))))
  (M 127 (M 223 (M 367 (D L) (D L)) (M 367 (M 601 L L) (M 601 L L))) (M 223 (M 367 (D L) L) (M 367 L L)))) (M 73
  (M 127 (M 223 (M 367 (D L) (D L)) (M 307 (M 367 L L) (M 367 (D L) L))) (M 223 (M 367 L L) (M 307 L L))) (M 127
  (M 223 (M 367 L L) (M 307 L L)) (M 223 L L)))) (M 43 (D (M 127 (M 151 (M 223 (M 367 L L) (M 367 L L)) (M 223
  (M 367 L L) (M 367 L L))) (M 151 (M 223 (M 367 L L) L) (M 223 L L)))) (D (M 127 (M 151 (M 223 L L) (M 223 L
  L)) (M 151 L L))))) (M 37 (M 41 (M 43 (M 73 (M 127 (M 163 (D (D L)) (D (D L))) (M 163 (D L) (D L))) (M 127 (M
  163 (D L) (D L)) (M 163 (D L) (D L)))) (M 73 (M 127 (M 163 (D L) (D L)) (M 163 (D L) L)) (M 127 (M 163 (D L)
  (D L)) (M 163 L L)))) (M 43 (M 47 (M 73 (M 127 (M 223 (D L) (D L)) (M 223 (D L) (D L))) (M 127 (M 223 (D L) (D
  L)) (M 223 L L))) (M 73 (M 83 (M 127 (D (M 331 L L)) (D L)) (M 127 (M 167 (D L) (M 191 (M 223 (D L) (D L)) (M
  223 (M 257 L (M 383 L L)) (M 257 L L)))) (M 167 L (M 191 (M 223 L L) L)))) (M 83 (M 127 (D L) (D L)) (M 127 (M
  167 (D L) (M 191 (M 223 (D L) L) (M 223 L L))) (M 167 L L))))) (M 47 (M 73 (M 127 (M 223 (D L) (M 307 L L)) (M
  223 L L)) (M 127 (M 223 L L) (M 223 L L))) (M 73 (M 83 (M 127 (D L) (D L)) (M 127 (M 131 (M 223 L L) (M 167 L
  (M 191 L L))) (M 131 L (M 167 L L)))) (M 83 (M 127 (D L) L) (M 127 (M 131 (M 223 L L) (M 167 L L)) L)))))) (M
  41 (M 43 (D (M 127 (M 151 (M 163 (D L) (D L)) (M 163 (D L) L)) L)) (D (M 127 L L))) (M 43 (M 47 (D (M 127 (M
  151 (M 223 L L) (M 223 L L)) (M 151 (M 223 L L) L))) (M 83 (M 127 (M 151 L L) L) (M 113 L L))) (M 47 (D (M 127
  (M 151 L L) L)) (M 83 (M 127 L L) (M 113 L L))))))) (M 23 (M 43 (M 79 (M 127 (M 157 (M 223 L L) L) L) (M 127
  (M 139 L L) L)) (M 79 (M 127 L L) (M 109 L L))) (M 29 (M 43 (D L) (D L)) (M 41 (M 43 (M 79 (M 127 L L) L) (M
  79 L L)) (M 43 (M 47 (M 79 (M 127 L L) (M 127 L L)) (M 59 (D L) (M 79 (M 83 L L) L))) (M 47 (M 79 (M 127 L L)
  L) (M 59 (D L) (M 79 L L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_36 : chk 17 c_36 [11,7,5,17,31,61] [13,3] 13 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_37 : T :=
  M 13 (M 19 (M 23 (M 37 (M 47 (M 73 (M 103 (M 127 (D (M 367 (M 733 (M 751 (M 823 (D L) (D L)) (M 823 (D L) L))
  (M 751 (M 823 (D L) L) (M 823 L L))) (D L))) (D (M 367 (D L) (D L)))) (M 127 (D (M 367 (D L) (D L))) (D (M 367
  L L)))) (M 103 (M 127 (D (M 367 (D L) (D L))) (D (M 367 L L))) (M 127 (D (M 367 L L)) (D L)))) (M 73 (M 103 (M
  127 (M 137 (D (D L)) (M 191 (M 367 (D L) (D L)) (M 367 L L))) (M 137 (D L) (M 191 (M 367 L L) (M 367 L L))))
  (M 127 (M 137 (D L) (M 191 (M 367 L L) (M 311 L L))) (M 137 (D L) (M 191 (M 367 L L) (M 311 L L))))) (M 103 (M
  127 (M 137 (D L) (M 191 (M 367 L L) (M 367 L L))) (M 137 (D L) (M 191 (M 367 L L) L))) (M 127 (M 137 (D L) (M
  191 (M 367 L L) (M 311 L L))) (M 137 (D L) (M 191 L L)))))) (M 47 (D (M 103 (M 127 (M 151 (D L) (D L)) (M 151
  (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))))) (D (M 103 (M 113 (M 127 (D L) L) (M 127 (M 137
  (M 151 (D L) (D L)) (M 151 (M 191 (M 367 L L) L) (M 191 L L))) (M 137 L L))) (M 113 L (M 127 (M 137 (M 151 (D
  L) L) (M 151 (M 191 L L) (M 191 L L))) L)))))) (M 37 (M 47 (M 73 (M 103 (M 127 (M 191 (D L) (M 281 L L)) (M
  191 L L)) (M 127 (M 191 (D L) L) (M 191 L L))) (M 103 (M 127 (M 191 (D L) L) (M 191 L L)) (M 127 (M 191 L L)
  L))) (M 71 (M 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) L)) (M 103 (M 127 (D L) L) L)) (M 73 (M 103 (M 127 (M
  191 L L) (M 191 L L)) (M 127 (M 191 L L) L)) (M 103 (M 127 (M 191 L L) L) (M 127 (M 191 L L) L))))) (M 47 (D
  (M 103 (M 113 L L) L)) (M 71 (M 103 L L) (M 103 L L))))) (M 23 (M 29 (D (M 103 L L)) (M 47 (M 79 (M 103 (M 127
  (M 157 L L) L) L) (M 103 L L)) (M 59 (M 103 L L) (M 79 (M 103 L L) (M 103 L L))))) (M 29 (M 47 (D L) (D L)) (M
  47 (M 59 (M 103 L L) (M 79 L L)) (M 59 L (M 71 L L)))))) (M 19 (M 23 (M 37 (M 41 (M 73 (M 127 L L) (M 127 L
  L)) (M 47 (M 73 (M 127 (M 223 L L) L) (M 127 L L)) (M 73 (M 83 L (M 127 L L)) (M 83 L L)))) (M 41 (D L) (M 47
  (D L) (M 83 L L)))) (M 37 (M 41 (M 47 (M 73 (M 127 L L) L) (M 73 L L)) (M 47 (M 73 (M 83 L L) L) (M 71 L L)))
  (M 41 (M 47 (D L) (D L)) (M 47 (M 83 L L) (M 71 L L))))) (M 23 (M 29 (D L) (M 41 (M 79 L L) (M 47 (M 79 L L)
  (M 59 L L)))) (M 29 (M 41 L (M 47 (D L) L)) (M 41 (M 47 L L) (M 47 (M 59 L L) L)))))
set_option maxHeartbeats 20000000 in
theorem hc_37 : chk 17 c_37 [7,5,17,31,61] [11,3] 11 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_38 : T :=
  M 11 (M 19 (M 23 (M 37 (M 43 (M 73 L L) (M 73 L L)) (M 43 (D L) (D L))) (M 37 (M 43 (M 47 (M 73 L L) (M 73 L
  L)) L) (M 43 L L))) (M 23 (M 43 L L) (M 29 (M 43 L L) (M 43 L L)))) (M 19 (M 23 (M 37 L L) (M 37 L L)) (M 23
  (M 29 L L) (M 29 L L)))
set_option maxHeartbeats 20000000 in
theorem hc_38 : chk 17 c_38 [5,17,31,61] [7,3] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_39 : T :=
  M 7 (M 11 (M 13 (M 23 (M 43 (M 47 (D L) (D L)) (M 47 (D L) (D L))) (M 43 (M 47 (D L) L) L)) (M 23 (M 41 L L)
  (M 41 L L))) (M 13 (M 23 (D L) (D L)) (M 23 (M 41 L L) (M 41 L L)))) (M 11 (D L) (D L))
set_option maxHeartbeats 20000000 in
theorem hc_39 : chk 17 c_39 [17,31,61] [5,3] 5 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_40 : T :=
  M 19 (M 37 (M 67 U (M 73 U (M 103 U (M 127 U (D (M 271 U (D (M 883 (D (D (D (M 8191 (D L) (D L))))) (M 1087 (M
  1663 (D (D (M 8191 (M 16381 (D (W 65521 [181] L)) (D L)) (D (D L))))) (D (M 3847 (D (M 8191 (D L) (D L))) (D
  (M 8191 (M 15391 L L) (M 15391 L L)))))) (M 1663 (D (D (M 8191 (D L) L))) (D (M 3847 (D L) (D L)))))))))))))
  (M 67 (M 103 (M 127 U (M 151 U (D (D (M 607 (M 823 (M 1213 (M 2143 (D (M 8191 U (D (D (D (D L)))))) (D (M 8191
  (M 16381 (D L) (D L)) (D (D L))))) (M 2143 (D (M 8191 (D L) (D L))) (D (M 8191 (D L) L)))) (M 1213 (M 2143 (D
  (M 8191 (M 13183 L L) L)) (D (M 8191 L L))) (M 2143 (D (M 8191 L L)) (D L)))) (M 823 (D (M 2143 (D L) (D L)))
  (D (M 2143 (D L) (D L))))))))) (M 127 (M 151 U (D (D (M 607 (M 1213 (M 1663 (M 2143 (D (M 8191 L L)) (D L)) (M
  1741 (D L) (M 2143 (M 3301 (D L) (D L)) (M 3301 L (D L))))) (M 1663 (M 2143 (D L) (D L)) (M 1741 (D L) (M 2143
  (M 3301 L L) (M 3301 L L))))) (D (M 1663 (M 2143 (D L) (D L)) (M 1741 (D L) (M 2143 L L)))))))) (M 151 (D (D
  (D (M 1663 L L)))) (D (D (M 607 (D L) (D L))))))) (M 103 (M 127 (M 151 (M 271 (M 541 U (M 823 U (D (D (M 4831
  (M 8191 (M 9661 (M 13183 (M 16381 (W 32761 [139] (W 34687 [181] (B 34687 (D L) (D L)))) (W 32761 [139] L)) (M
  16381 (W 26161 [139] (B 26161 (W 34687 [181] (B 34687 L L)) (W 34687 [181] (B 34687 L L)))) (W 26161 [139] (B
  26161 L (M 34687 L L))))) (M 13183 (M 16381 (D L) (D L)) (M 16381 (M 26161 L L) (M 26161 L L)))) (M 9661 (M
  13183 (W 26365 [139] L) (W 26161 [139] (B 26161 L L))) (M 13183 (D L) (M 26161 L L)))) (M 8191 (M 13183 (M
  16381 (D L) (D L)) (M 16381 (M 26161 L L) (M 26161 L L))) (M 13183 (D L) L))))))) (D (M 823 (M 1087 (D (D (M
  4831 (M 8191 L L) L))) (D (D L))) (M 1087 (D (D L)) (D (D L)))))) (M 271 (M 541 (M 607 (M 823 (M 1213 (D (M
  4327 (M 8191 (D L) L) (M 8191 L L))) (D (M 4327 (M 8191 L L) L))) (M 1213 (D (M 4327 L L)) (D (M 4327 L L))))
  (M 823 (D (D L)) (D (D L)))) (M 607 (M 823 (M 1213 (D (D L)) (D (D L))) (M 1213 (D L) (D L))) (M 823 (D (D L))
  (D L)))) (D (M 607 (M 823 (M 1087 (M 1213 (D L) (D L)) (M 1213 (D L) (D L))) (M 1087 (M 1213 (D L) (D L)) (M
  1213 (D L) (D L)))) (M 823 (M 1087 (D L) (M 1291 L L)) (M 1087 (D L) L)))))) (M 151 (M 271 (M 541 (M 823 (D (D
  L)) (D L)) (M 823 (D L) (D L))) (D (M 823 (M 1087 L L) L))) (M 271 (M 541 (M 607 (M 823 (M 1213 L L) (M 1213 L
  L)) (M 823 L L)) (M 607 (M 823 L L) (M 823 L L))) (D L)))) (M 127 (M 151 (M 271 (M 541 (D (M 1663 L L)) (D (M
  1663 L L))) (D (M 883 L L))) (M 271 (M 541 (M 607 (D L) (D L)) (M 607 (D L) (D L))) (D (M 607 (M 883 L L)
  L)))) (M 151 (M 271 (M 541 (D L) (D L)) (D L)) (M 271 (D L) (D L))))))) (D (M 67 (M 79 (M 103 (M 127 (M 157 (M
  313 (D L) (D L)) (D (D L))) (M 157 (D L) (D L))) (M 127 (M 157 (D L) (D L)) (M 157 (D L) (D L)))) (M 103 (M
  127 (D L) (D L)) (M 127 (D L) (D L)))) (M 79 (M 103 (M 127 (M 157 (M 271 (M 313 (M 541 L L) L) (M 313 L L)) (M
  271 L L)) (M 157 (M 271 L L) (M 271 L L))) (M 127 (M 157 (M 271 L L) (M 271 L L)) (M 157 (M 271 L L) L))) (M
  103 (M 127 (D L) (D L)) (M 127 (D L) L)))))
set_option maxHeartbeats 20000000 in
theorem hc_40 : chk 257 c_40 [17,13,7,5,11,31,43,61,257] [3] 17 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_41 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_41 : chk 257 c_41 [47,37,23,19,13,7,5,11,31,43,61,257] [17,3] 47 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_42 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_42 : chk 257 c_42 [103,73,37,23,19,13,7,5,11,31,43,61,257] [47,17,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_43 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_43 : chk 257 c_43 [127,73,37,23,19,13,7,5,11,31,43,61,257] [103,47,17,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_44 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_44 : chk 257 c_44 [137,73,37,23,19,13,7,5,11,31,43,61,257] [127,103,47,17,3] 137 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_45 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_45 : chk 257 c_45 [191,73,37,23,19,13,7,5,11,31,43,61,257] [137,127,103,47,17,3] 191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_46 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_46 : chk 257 c_46 [311,73,37,23,19,13,7,5,11,31,43,61,257] [191,137,127,103,47,17,3] 311 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_47 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_47 : chk 257 c_47 [383,367,73,37,23,19,13,7,5,11,31,43,61,257] [311,191,137,127,103,47,17,3] 383 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_48 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_48 : chk 257 c_48 [733,367,73,37,23,19,13,7,5,11,31,43,61,257] [383,311,191,137,127,103,47,17,3] 733 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_49 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_49 : chk 257 c_49 [1663,367,73,37,23,19,13,7,5,11,31,43,61,257] [733,383,311,191,137,127,103,47,17,3] 1663 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_50 : T :=
  M 8191 (M 11743 U (M 16381 U (D (D (D (M 131071 (M 262111 (D L) (D L)) (M 262111 (D L) L))))))) (M 11743 (D (D
  (D (M 131071 (D L) L)))) (D (D (D L))))
set_option maxHeartbeats 20000000 in
theorem hc_50 : chk 257 c_50 [5693,367,73,37,23,19,13,7,5,11,31,43,61,257] [1663,733,383,311,191,137,127,103,47,17,3] 5693 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_51 : T :=
  M 8191 U (M 11743 U (D (M 24571 (D (W 60727 [157] (B 60727 U (D (M 131071 U (M 242911 U (D (M 524287 (M 786271
  U (W 1048573 [229] (B 1048573 U (D (D (D (D L))))))) (M 786271 (W 1572541 [229] (D (D (D L)))) (W 1572541
  [229] (D (D L)))))))))))) (D (M 60727 (M 121453 (M 131071 (D (D (M 524287 (W 1048573 [401] (B 1048573 (M
  1572607 (D L) (D L)) (M 1572607 (D L) L))) (W 1048573 [401] (M 1572607 L L))))) (D (D (M 524287 (W 1048573
  [401] L) (W 1048573 [401] L))))) (M 131071 (D (D (M 524287 (D L) (D L)))) (D (D L)))) (D (M 131071 (M 242911
  (D L) (D L)) (M 242911 (D L) L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_51 : chk 257 c_51 [7591,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [5693,1663,733,383,311,191,137,127,103,47,17,3] 7591 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_52 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_52 : chk 257 c_52 [9343,8191,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 9343 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_53 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_53 : chk 257 c_53 [11743,8191,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [9343,7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 11743 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_54 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_54 : chk 257 c_54 [16381,8191,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [11743,9343,7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 16381 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_55 : T :=
  M 30367 U (M 38167 U (W 76333 [157] (M 131071 (M 149503 U (M 152671 U (M 262111 (M 524221 U (M 524287 U (M
  786271 U (D (W 3145081 [173] (W 4194271 [137] (B 4194271 (W 8388541 [137] (M 9771007 (M 14349463 (D L) (D L))
  (W 14349463 [151] (B 14349463 (D L) (D L))))) (W 8388541 [137] (M 9771007 (M 14349463 (D L) (D L)) (M 13631383
  (W 14349463 [151] (B 14349463 (D L) (D L))) (W 14349463 [151] (B 14349463 (D L) (D L))))))))))))) (D (M 524287
  (M 786271 (M 851863 (M 1048573 U (D (W 4194271 [137] (B 4194271 (W 8388541 [953] (W 16777081 [151] (M 16777183
  (W 33554167 [2531] (B 33554167 (M 38273023 (D (D (D L))) (D (M 124371997 (D L) (D L)))) (M 38273023 (D (W
  153092089 [229] L)) (D (M 124371997 L L))))) (W 33554167 [2531] (B 33554167 (M 38273023 (D (D L)) (D (M
  124371997 L L))) (M 38273023 (D (W 153092089 [229] L)) (D (M 124371997 L L)))))))) (W 8388541 [953] (W
  16777081 [151] (M 16777183 (W 33554365 [2531] (M 38273023 (M 67108351 L L) (M 67108351 L L))) (W 33554365
  [2531] (M 38273023 (M 67108351 L L) L))))))))) (M 1048447 (M 1048573 U (M 2096893 (W 4193785 [137] (M 4194271
  U (D (M 9771007 (M 16777183 (W 33554365 [2531] (M 38273023 U (M 67108351 U (W 134216701 [4987] (D (W 459182263
  [137,14447] (B 459182263 (W 918364525 [233] (W 1836729049 [8941] L)) (W 918364525 [233] (W 1610283007
  [359,8941] (B 1610283007 L L)))))))))) (W 33554365 [2531] (M 38273023 (M 67108351 (D (D (W 536866801 [137]
  L))) (D (D (W 536866801 [137] L)))) (M 67108351 (D (D (W 459182263 [137,14447] (B 459182263 L L)))) (W
  134216701 [4987] (D L)))))) (M 13631383 (W 16777183 [151] (B 16777183 (W 33554365 [2531] (M 38273023 (D (D (D
  (W 577122913 [233] (B 577122913 (D L) (W 1154245825 [211] L)))))) (D (D (W 306184177 [14447] (M 459182263 L
  L)))))) (W 33554365 [2531] (M 38273023 (D (D (D L))) (D (D (W 306184177 [14447] L))))))) (W 16777183 [151,557]
  (B 16777183 (W 33554365 [2531,5087] (M 38273023 (M 67108351 (M 109051903 (D (D L)) (W 218103805 [1307,5387] (D
  L))) (M 109051903 (D (D L)) (W 218103805 [1307,5387] L))) (M 67108351 (M 109051903 (D L) (W 218103805
  [883,1307,5387] L)) (W 109051903 [4987] (B 109051903 (D L) (W 218103805 [883,1307,5387] L)))))) (W 33554365
  [2531,5087] (M 38273023 (M 67108351 (M 109051903 (D L) (W 218103805 [1307,5387] L)) (M 109051903 (D L) (W
  218103805 [1307,5387] L))) (M 67108351 (M 109051903 (D L) (W 218103805 [883,1307,5387] L)) (W 109051903 [4987]
  (B 109051903 L L)))))))))))) (W 4193785 [137] (M 4194271 (D (M 9771007 (M 16777183 (W 33554167 [2531] (B
  33554167 (M 38273023 (D (D L)) (D L)) (M 38273023 (D L) (D L)))) (W 33554167 [2531] (B 33554167 (M 38273023 (D
  L) (D L)) (M 38273023 (D L) (D L))))) (W 16777183 [151,557] (B 16777183 (W 33554167 [2531,4007,5087] (B
  33554167 (M 38273023 (D L) (D L)) (M 38273023 (D L) (D L)))) (W 33554167 [2531,4007,5087] (B 33554167 (M
  38273023 (D L) (D L)) (M 38273023 (D L) (D L)))))))) (D (M 9771007 (M 16777183 (W 33554365 [2531] L) (W
  33554365 [2531] L)) (M 13631383 (W 16777183 [151] (B 16777183 (W 33554365 [2531] L) (W 33554365 [2531] L))) (W
  16777183 [151,557] (B 16777183 (W 33554365 [2531,4007,5087] L) (W 33554365 [2531,4007,5087] L)))))))))) (M
  1048573 (D (W 4194271 [137] (B 4194271 (D (M 9771007 (W 19542013 [1531] (W 33554167 [2531] (B 33554167 (M
  38273023 (D L) (D L)) (M 38273023 (D L) (D L))))) (W 19542013 [151,1531] (W 33554167 [2531,5087] (B 33554167
  (M 38273023 (D L) (W 76546045 [601] L)) (M 38273023 (D L) (W 76546045 [601] L))))))) (D (M 9771007 (W 19542013
  [1531] (W 38273023 [2531] (B 38273023 L L))) (M 13631383 (W 27262765 [151,1531,2531] (M 38273023 L L)) (W
  27262765 [151,1531,2531] (W 38273023 [5087] (B 38273023 L L))))))))) (D (W 4194271 [137] (B 4194271 (D (M
  9771007 (W 16777183 [1531] (B 16777183 L L)) (W 16777183 [151,557,1531] (B 16777183 L L)))) (D (M 9771007 (W
  16777183 [1531] (B 16777183 L L)) (M 13631383 L L))))))))) (M 851863 (M 1048573 (D (W 4194271 [137] (B 4194271
  (W 8388541 [953] (W 14349463 [151] (B 14349463 (D (M 33554167 (D L) L)) (D (M 33554167 L L))))) (W 8388541
  [953] (W 14349463 [151] (B 14349463 (D L) (D L))))))) (D (W 4194271 [137] (B 4194271 (W 8388541 [953] (W
  14349463 [151] (B 14349463 L L))) (W 8388541 [953] (W 14349463 [151] (B 14349463 L L))))))) (M 1048447 (M
  1048573 (M 2096893 (W 4193785 [137,173] (M 4194271 (D (M 9771007 (M 14349463 (D (M 33554167 (D (D (D L))) (D
  (D (W 268433329 [229] L))))) (D (M 33554167 (M 38273023 (W 76546045 [2213] (D (D L))) (W 76546045 [2213] (D
  L))) (M 38273023 (W 76546045 [2213] (W 153092089 [229] L)) (W 76546045 [2213] (W 153092089 [229] L)))))) (W
  14349463 [151] (B 14349463 (D (M 33554167 (D (M 109051903 L L)) (D (M 109051903 L L)))) (D (W 33554167 [5087]
  (B 33554167 (M 38273023 (W 76546045 [2213] (M 109051903 L L)) (W 76546045 [2213] (M 109051903 L L))) (M
  38273023 (W 76546045 [2213] (M 109051903 L L)) (W 76546045 [2213] L))))))))) (D (M 9771007 (M 14349463 (D (D
  L)) (D (M 38273023 (W 67108351 [2213] (B 67108351 L L)) (W 67108351 [2213] (B 67108351 L L))))) (M 13631383 (W
  14349463 [151] (B 14349463 (D (D L)) (D (M 38273023 (W 76546045 [2213] L) L)))) (W 14349463 [151] (B 14349463
  (D (D L)) (D (W 38273023 [5087] (B 38273023 (W 67108351 [2213] (B 67108351 L L)) L)))))))))) (W 4193785
  [137,173] (M 4194271 (D (M 9771007 (M 14349463 (D L) (D L)) (W 14349463 [151] (B 14349463 (W 28698925 [4007]
  L) (W 28698925 [4007] L))))) (D (M 9771007 (M 14349463 (D L) (D L)) (M 13631383 (W 14349463 [151] (B 14349463
  (D L) (D L))) (W 14349463 [151] (B 14349463 (W 28698925 [4007] L) (W 28698925 [4007] L))))))))) (M 2096893 (W
  4193785 [137,173] (M 4194271 (D (M 9771007 (M 14349463 L (M 16777183 L L)) (W 14349463 [151,557] (B 14349463 L
  (M 16777183 L L))))) (D (M 9771007 (M 14349463 L L) (M 13631383 L L))))) (W 4193785 [137,173] (M 4194271 (D (M
  9771007 (M 14349463 L L) (W 14349463 [151,557] (B 14349463 L L)))) (D (M 9771007 L L)))))) (M 1048573 (D (W
  4194271 [137,173] (B 4194271 (D (M 9771007 (M 14349463 L L) (W 14349463 [151] (B 14349463 L L)))) (D (M
  9771007 L L))))) (D (W 4194271 [137,173] (B 4194271 (D L) (D L)))))))) (M 786271 (M 851863 (D (D (W 4194271
  [137] (B 4194271 (W 8388541 [953] L) (W 8388541 [953] L))))) (M 1048447 (M 2096893 (W 4193785 [137] (M 4194271
  (D (M 9771007 L L)) (D L))) (W 4193785 [137] (M 4194271 (D L) (D L)))) (D (W 4193785 [137] (M 4194271 (D L) (D
  L)))))) (M 851863 (D (D (W 4194271 [137] (B 4194271 L L)))) (M 1048447 (M 2096893 (W 4193785 [137,173] (M
  4194271 (D L) (D L))) (W 4193785 [137,173] L)) (D (W 4193785 [137,173] L)))))))))) (M 149503 (M 152671 U (M
  262111 (M 524221 (M 524287 U (M 786271 U (D (W 3145081 [173] (D (M 9771007 U (M 15548311 U (W 31096621 [1447]
  (W 62193241 [2213] (W 109051903 [593] (B 109051903 U (W 218103805 [5387,6829] (W 436207609 [487,839] (W
  872415217 [211,233,271,4951] (W 1744830433 [179] (W 1755763231 [229] (B 1755763231 (M 2147483647 (M 3511526461
  (W 7023052921 [9241] L) (W 7023052921 [9241] L)) (M 3511526461 (D L) L)) (M 2147483647 (M 3751303711 L (W
  7502607421 [467,1877,9241,56821] L)) (M 3751303711 L L))))))))))))))))))) (M 524287 (M 786271 U (M 1048573 U
  (D (W 4194289 [173] (W 8388577 [137] (M 9771007 U (W 15548311 [557] (B 15548311 U (M 16777183 U (W 33554365
  [761] (W 67108729 [593,2213] (M 109051903 U (W 218103805 [1493,5387,6829] (W 384826657 [839] (B 384826657 (W
  769653313 [233,5197] (W 1539306625 [179] (W 2147483647 [229] (B 2147483647 (W 4294967293 [56821] (W 8589934585
  [9241] (W 17179869169 [541,5003,8039] L))) (W 4294967293 [56821] (D L)))))) (W 769653313 [233,4951,5197] (W
  872413567 [211] (B 872413567 (D (M 1755763231 (M 2147483647 (M 3511526461 (W 7023052921 [9241] (W 14046105841
  [5003,8039] L)) (W 7023052921 [9241] L)) (M 3511526461 (D L) (D L))) (M 2147483647 (D (W 8589934585 [9241] L))
  (D (D L))))) (W 1744827133 [179] (W 1755763231 [229] (B 1755763231 (M 2147483647 (M 3489654271 (M 3511526461
  (W 7023052921 [9241,50647] L) (W 7023052921 [9241,50647] L)) (M 3511526461 (W 7023052921 [9241] L) (W
  7023052921 [9241] L))) (M 3489654271 (M 3511526461 (W 7023052921 [50647] L) (W 7023052921 [50647] L)) (M
  3511526461 (D L) (D L)))) (M 2147483647 (M 2501063161 (W 5002126321 [9241] L) (M 3489654271 (W 6979308541
  [9241] L) (M 3751303711 (W 7502607421 [9241] L) (W 7502607421 [467,9241,12619,56821] L)))) (M 2501063161 (D L)
  (M 3489654271 (D L) (M 3751303711 L (W 7502607421 [467,12619,56821] L)))))))))))))))))))))))))) (M 786271 (D
  (D (D (W 9771007 [137] (B 9771007 (D (W 39084025 [761,2531] L)) (M 15548311 (W 31096621 [2531] L) (W 31096621
  [2531] L))))))) (D (W 3145081 [173] (D (W 9771007 [137] (B 9771007 L L)))))))) (D (M 524287 (M 786271 (M
  851863 (M 1048573 (D (D (W 8388577 [953] (D (W 33554305 [2531] L))))) (D (D (W 8388577 [953] (D L))))) (M
  1048447 (M 1048573 (M 2096893 (D (D (M 9771007 (D (W 39084025 [2531] (D (D (W 312672193 [839] L))))) (M
  15548311 (W 31096621 [2531] (D (D (D L)))) (W 31096621 [2531] (D (W 109051903 [593] (B 109051903 L L))))))))
  (D (D (M 9771007 (D (W 39084025 [2531] L)) (M 15548311 (W 31096621 [2531] L) (W 31096621 [2531,4007] L))))))
  (M 2096893 (D (D (M 9771007 (M 16777183 L L) (W 15548311 [557] (B 15548311 L L))))) (D (D (M 9771007 L (W
  15548311 [557] (B 15548311 L L))))))) (M 1048573 (D (D (D (M 9771007 L (M 15548311 L L))))) (D (D (D L))))))
  (M 851863 (M 1048573 (D (D (W 8388577 [953] L))) (D (D (W 8388577 [953] L)))) (M 1048447 (M 1048573 (M 2096893
  (W 4193785 [173] (D (M 9771007 (D L) (M 15548311 L L)))) (W 4193785 [173] (D L))) (M 2096893 (W 4193785 [173]
  (D L)) (W 4193785 [173] (D L)))) (M 1048573 (D (W 4194289 [173] (D L))) (D (W 4194289 [173] L)))))) (M 786271
  (M 851863 (D (D (D L))) (M 1048447 (M 2096893 (D (D L)) (D L)) (D (D L)))) (M 851863 (D (D L)) (M 1048447 (M
  2096893 (W 4193785 [173] L) (W 4193785 [173] L)) (D (W 4193785 [173] L))))))))) (M 152671 (M 262111 (M 524221
  (M 524287 U (M 786271 U (D (D (W 6290161 [101] (D (M 14349463 (W 28698925 [1447,2357] (D (D (D L)))) (W
  28698925 [1447,2357] (M 38273023 (W 76546045 [2213] (D L)) (W 76546045 [2213] (D L))))))))))) (M 524287 (M
  786271 U (M 1048573 U (D (D (W 8388577 [101,137] (M 14349463 (M 16777183 (W 33554365 [761,2357] (D (D (D (M
  312670207 (W 625340413 [233,5197] (D L)) (W 625340413 [233,5197] (D L))))))) (W 33554365 [761,2357] (D (D (D
  L))))) (M 16777183 (W 33554365 [761,2357] (M 38273023 (W 76546045 [2213] (D (D L))) (W 76546045 [2213] (D (W
  306184177 [151] L))))) (W 33554365 [761,2357] (M 38273023 (W 76546045 [2213] (D L)) (W 76546045 [2213] (D
  L))))))))))) (M 786271 (D (D (W 6290161 [101] (W 12580321 [137] (W 25160641 [2357] L))))) (D (D (W 6290161
  [101] L)))))) (D (M 524287 (M 786271 (M 1048447 (M 1048573 (M 2096893 (D (W 8387569 [101] (D (W 33550273
  [2357,2531] (M 38273023 (D L) (D L)))))) (D (W 8387569 [101] (D (W 33550273 [2357,2531] L))))) (M 2096893 (D
  (W 8387569 [101] (D L))) (D (W 8387569 [101] L)))) (M 1048573 (D (D (W 8388577 [101] L))) (D (D (W 8388577
  [101] L))))) (M 1048447 (M 1048573 (M 2096893 (D (W 8387569 [101] (M 14349463 L L))) (D (W 8387569 [101] L)))
  (M 2096893 (D (W 8387569 [101] L)) (D (W 8387569 [101] L)))) (M 1048573 (D (D (W 8388577 [101] L))) (D (D
  L))))) (M 786271 (M 1048447 (M 2096893 (D L) (D L)) (D (D L))) (M 1048447 (M 2096893 (D L) (D L)) (D L))))))
  (M 262111 (M 524221 (M 524287 (M 786271 (M 1048573 (D (W 4194289 [137] (D L))) (D (W 4194289 [137] (D L)))) (M
  1048573 (D (W 4194289 [137,173] L)) (D (W 4194289 [137,173] L)))) (M 786271 (D (D L)) (D (W 3145081 [173]
  L)))) (M 524287 (M 786271 (M 1048573 (D (W 4194289 [137] L)) (D (W 4194289 [137] L))) (M 1048573 (D (W 4194289
  [137,173] L)) (D (W 4194289 [137,173] L)))) (M 786271 (D (D L)) (D (W 3145081 [173] L))))) (D (M 524287 (M
  786271 (M 851863 (M 1048573 (D L) (D L)) (M 1048447 (M 1048573 (M 2096893 (W 4193785 [137] L) (W 4193785 [137]
  L)) (M 2096893 L L)) (M 1048573 (D L) (D L)))) (M 851863 (M 1048573 (D L) (D L)) (M 1048447 (M 1048573 (M
  2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))))) (M 786271 (M 851863 (D L) (M 1048447 (D L) (D L))) (M
  851863 (D L) (M 1048447 (D L) (D L))))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_55 : chk 257 c_55 [24571,8191,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [16381,11743,9343,7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 24571 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_56 : T :=
  M 30367 (M 60733 (D (M 131071 U (M 262111 U (D (M 524287 (M 1048447 (M 1048573 U (M 1572607 (M 2096893 U (W
  4193785 [761] (W 8387569 [673] (D (M 16777183 (D (M 44578021 (W 89156041 [4099] L) (W 89156041 [4099] L))) (D
  (M 44578021 (W 89156041 [4099] L) (W 89156041 [4099] L)))))))) (M 2096893 (D (W 8387569 [673] (D (M 16777183
  (M 25161727 (M 44578021 (W 89156041 [197] L) (W 89156041 [197] L)) (M 44578021 L L)) (M 25161727 (M 44578021 L
  L) (M 44578021 L L)))))) (D (W 8387569 [673] (D L)))))) (M 1048573 (M 1572607 (D (W 6290425 [761] (W 12580849
  [673] (W 25161697 [1531] (M 44578021 (W 89156041 [4099] L) (W 89156041 [4099] L)))))) (D (D (W 12580849 [673]
  (W 25161697 [1531] L))))) (M 1572607 (D (W 6290425 [761] (W 12580849 [673] L))) (D (D (W 12580849 [673]
  L)))))) (M 1048447 (M 1572607 (M 2096893 (W 4193785 [761] (W 8387569 [673] L)) (W 4193785 [761] (W 8387569
  [673] L))) (M 2096893 (D (W 8387569 [673] L)) (D (W 8387569 [673] L)))) (M 1572607 (D (W 6290425 [761] L)) (D
  (D L))))))))) (D (M 131071 (M 262111 (M 524221 (M 524287 (W 1048573 [881] (B 1048573 (M 1572607 (D (W 4194271
  [761] (B 4194271 (D L) (D L)))) (D (M 4194271 (D L) L))) (M 1572607 (D (W 4194271 [761] (B 4194271 L L))) (D
  (M 4194271 L L))))) (W 1048573 [881] (M 1572607 (D L) (D L)))) (M 524287 (W 1048573 [881] (B 1048573 (M
  1572607 (D L) (D L)) (M 1572607 (D L) (D L)))) (W 1048573 [881] (M 1572607 (D L) (D L))))) (D (M 524287 (W
  1048447 [881] (B 1048447 (M 1048573 (M 1572607 (M 2096893 (W 4193785 [761] L) L) (M 2096893 L L)) (M 1572607
  (M 2096893 L L) (M 2096893 L L))) (M 1048573 (M 1572607 (D L) (D L)) (M 1572607 (D L) L)))) (W 1048447 [881]
  (B 1048447 (M 1572607 L L) (M 1572607 L L)))))) (M 262111 (M 524221 (M 524287 (W 1048573 [881] (B 1048573 (M
  1572607 L L) (M 1572607 L L))) (W 1048573 [881] L)) (M 524287 (W 1048573 [881] L) (W 1048573 [881] L))) (D (M
  524287 (W 1048447 [881] (B 1048447 L L)) (W 1048447 [881] (B 1048447 L L)))))))) (M 38167 (M 76333 (M 131071
  (M 149503 U (M 262111 (M 524221 (M 524287 U (W 1048573 [313] (M 1572607 U (D (M 4194271 (D (M 9770623 (W
  19541245 [1447] (M 25161727 (M 33554167 (M 38273023 (W 76546045 [197] (D (D (W 612368353 [233] L)))) (W
  76546045 [197] (D (D L)))) (M 38273023 (W 76546045 [197] (W 153092089 [229] (D L))) (W 76546045 [197] (W
  153092089 [229] (D L))))) (M 33554167 (M 38273023 (D (M 100646911 (D (D L)) (D (D L)))) (D (M 100646911 (D L)
  (D L)))) (M 38273023 (D (M 100646911 (W 201293821 [229] L) (W 201293821 [229] L))) (D (M 100646911 (W
  201293821 [229] L) (W 201293821 [229] L))))))) (W 19541245 [1447] (M 25161727 (M 33554167 (M 38273023 (W
  76546045 [197] (D L)) (W 76546045 [197] (D L))) (M 38273023 (W 76546045 [197] (W 153092089 [229] L)) (W
  76546045 [197] (W 153092089 [229] L)))) (M 33554167 (M 38273023 (D (M 100646911 L L)) (D L)) (M 38273023 (D L)
  (D L))))))) (D (M 9770623 (W 19541245 [1447] (M 25161727 (M 38273023 (W 67108351 [197] (B 67108351 L L)) (W
  67108351 [197] (B 67108351 L L))) (M 38273023 (M 67108351 L L) (M 67108351 L L)))) (W 19541245 [1447] (M
  25161727 (M 38273023 L L) (M 38273023 L L)))))))))) (M 524287 (W 1048573 [313] (B 1048573 U (M 1572607 U (D (M
  4194271 (W 8388541 [137] (M 9770623 (M 16777183 (M 25161727 (W 33554167 [761] (B 33554167 U (M 38273023 U (W
  76546045 [197] (W 153092089 [229] (D (W 612368353 [233,5197] (W 1224736705 [5059] L)))))))) (W 33554167 [761]
  (B 33554167 (M 38273023 (D (M 100646911 U (D (D (W 805175281 [233,5197] (M 1073733343 (W 2147466685 [839] (M
  2147483647 (D (W 8589934585 [9241] L)) (D (D L)))) (W 2147466685 [839] (M 2147483647 (D (W 8589934585 [9241]
  L)) (D L))))))))) (D (M 100646911 (D (D (W 805175281 [233,5197] L))) (D (D (W 805175281 [233,5197] L)))))) (M
  38273023 (D (M 100646911 (W 201293821 [229] (D (W 805175281 [233,5197] L))) (W 201293821 [229] (D (W 805175281
  [233,5197] L))))) (D (M 100646911 (W 201293821 [229] (D L)) (W 201293821 [229] (D L)))))))) (M 25161727 (W
  33554167 [761] (B 33554167 (M 38273023 (W 76546045 [197] (D (D (W 612368353 [233,5197] (W 1073733343 [5059] (B
  1073733343 L L)))))) (W 76546045 [197] (D (D (W 612368353 [233,5197] L))))) (M 38273023 (W 76546045 [197] (W
  153092089 [229] (D L))) (W 76546045 [197] (W 153092089 [229] (D L)))))) (W 33554167 [761] (B 33554167 (M
  38273023 (D (M 100646911 (D (D L)) (D (D L)))) (D (M 100646911 (D L) (D L)))) (M 38273023 (D (M 100646911 (W
  201293821 [229] L) (W 201293821 [229] L))) (D (M 100646911 (W 201293821 [229] L) (W 201293821 [229] L))))))))
  (M 16777183 (M 25161727 (W 33554167 [761] (B 33554167 (M 38273023 (W 76546045 [197] (D (D L))) (W 76546045
  [197] (D (W 306184177 [113] L)))) (M 38273023 (W 76546045 [197] (W 153092089 [229] (D L))) (W 76546045 [197]
  (W 153092089 [229] L))))) (W 33554167 [761] (B 33554167 (M 38273023 (D (M 100646911 (D L) (D L))) (D (M
  100646911 (W 201293821 [113] L) (W 201293821 [113] L)))) (M 38273023 (D (M 100646911 (W 201293821 [229] L) (W
  201293821 [229] L))) (D (M 100646911 (W 201293821 [113,229] L) L)))))) (M 25161727 (W 33554167 [761] (B
  33554167 (M 38273023 (W 76546045 [197] (D L)) (W 76546045 [197] (D L))) (M 38273023 (W 76546045 [197] (W
  153092089 [229] L)) (W 76546045 [197] (W 153092089 [229] L))))) (W 33554167 [761] (B 33554167 (M 38273023 (D
  (M 100646911 (D L) L)) (D (M 100646911 L L))) (M 38273023 (D (M 100646911 L L)) (D L)))))))) (W 8388541 [137]
  (M 9770623 (M 16777183 (M 25161727 (W 38273023 [761] (B 38273023 (W 67108351 [197] (B 67108351 (D L) (D L)))
  (W 67108351 [197] (B 67108351 L L)))) (W 38273023 [761] (B 38273023 (M 67108351 L L) (M 67108351 L L)))) (M
  25161727 (W 38273023 [761] (B 38273023 (W 67108351 [197] (B 67108351 L L)) (W 67108351 [197] (B 67108351 L
  L)))) (W 38273023 [761] (B 38273023 (M 67108351 L L) (M 67108351 L L))))) (M 16777183 (M 25161727 (W 38273023
  [761] (B 38273023 (W 67108351 [197] (B 67108351 L L)) (W 67108351 [197] (B 67108351 L L)))) (W 38273023 [761]
  (B 38273023 (M 67108351 L L) (M 67108351 L L)))) (M 25161727 (W 38273023 [761] (B 38273023 (W 67108351 [197]
  (B 67108351 L L)) L)) (W 38273023 [761] (B 38273023 L L))))))))))) (W 1048573 [313] (M 1572607 (D (W 4194271
  [761] (B 4194271 (W 8388541 [137] (M 9770623 (D L) L)) (W 8388541 [137] L)))) (D (M 4194271 (W 8388541 [137]
  L) (W 8388541 [137] L))))))) (D (M 524287 (W 1048447 [313] (B 1048447 (M 1048573 (M 1572607 (M 2096893 (W
  4193785 [761] (M 4194271 (D (M 9770623 (D L) (D L))) (D (M 9770623 (D L) (D L))))) (W 4193785 [761] (M 4194271
  (D (M 9770623 (D L) (D L))) (D (M 9770623 (D L) L))))) (M 2096893 (D (M 4194271 (D (M 9770623 (D L) L)) (D (M
  9770623 L L)))) (D (M 4194271 (D L) (D L))))) (M 1572607 (M 2096893 (W 4193785 [761] (M 4194271 (D L) (D L)))
  (W 4193785 [761] (M 4194271 (D L) (D L)))) (M 2096893 (D (M 4194271 (D L) (D L))) (D (M 4194271 (D L) (D
  L)))))) (M 1048573 (M 1572607 (D (W 4194271 [761] (B 4194271 (D L) (D L)))) (D (M 4194271 (D L) (D L)))) (M
  1572607 (D (W 4194271 [761] (B 4194271 (D L) (D L)))) (D (M 4194271 L L)))))) (W 1048447 [313] (B 1048447 (M
  1572607 (M 2096893 (W 4193785 [761] L) (W 4193785 [761] L)) (M 2096893 (D L) (D L))) (M 1572607 (D L) (D
  L)))))))) (M 149503 (M 262111 (M 524221 (M 524287 U (W 1048573 [313] (M 1572607 (D (W 6290425 [761] (M 9770623
  (W 19541245 [1447] L) (W 19541245 [1447] L)))) (D (D (M 9770623 L L)))))) (M 524287 (W 1048573 [313] (B
  1048573 (M 1572607 U (D (D (W 9770623 [137] (B 9770623 (D (M 25161727 (W 50323453 [761] L) (W 50323453 [761]
  L))) (D (M 25161727 (W 50323453 [761] L) (W 50323453 [761] L)))))))) (M 1572607 (D (W 6290425 [761] (W 9770623
  [137] (B 9770623 (M 16777183 (W 33554365 [761] L) (W 33554365 [761] L)) (M 16777183 (W 33554365 [761] L) (W
  33554365 [761] L)))))) (D (D (W 9770623 [137] (B 9770623 (M 16777183 L L) (M 16777183 L L)))))))) (W 1048573
  [313] (M 1572607 (D (W 6290425 [761] L)) (D (D L)))))) (D (M 524287 (W 1048447 [313] (B 1048447 (M 1048573 (M
  1572607 (M 2096893 (W 4193785 [761] (D L)) (W 4193785 [761] (D L))) (M 2096893 (D (D L)) (D (D L)))) (M
  1572607 (M 2096893 (W 4193785 [761] (D L)) (W 4193785 [761] L)) (M 2096893 (D L) (D L)))) (M 1048573 (M
  1572607 (D (W 6290425 [761] L)) (D (D L))) (M 1572607 (D L) (D L))))) (W 1048447 [313] (B 1048447 (M 1572607
  (M 2096893 (W 4193785 [761] L) (W 4193785 [761] L)) (M 2096893 (D L) L)) (M 1572607 (D L) (D L))))))) (M
  262111 (M 524221 (M 524287 (W 1048573 [313] (B 1048573 (M 1572607 (D L) (D L)) (M 1572607 (D L) (D L)))) (W
  1048573 [313] (M 1572607 (D L) L))) (M 524287 (W 1048573 [313] (B 1048573 (M 1572607 (D L) (D L)) (M 1572607
  (D L) (D L)))) (W 1048573 [313] (M 1572607 L L)))) (D (M 524287 (W 1048447 [313] (B 1048447 (M 1048573 (M
  1572607 L L) (M 1572607 L L)) (M 1048573 (M 1572607 L L) (M 1572607 L L)))) (W 1048447 [313] (B 1048447 L
  L))))))) (M 131071 (M 149503 (M 262111 (M 524221 (M 524287 (M 1048573 (M 1572607 (D (W 4194271 [761] (B
  4194271 (D L) (D L)))) (D (M 4194271 (D L) L))) (M 1572607 (D (W 4194271 [761] (B 4194271 L L))) (D (M 4194271
  L L)))) (D (M 1572607 (D L) (D L)))) (M 524287 (M 1048573 (M 1572607 (D L) (D L)) (M 1572607 (D L) (D L))) (D
  (M 1572607 (D L) (D L))))) (D (M 524287 (M 1048447 (M 1048573 (M 1572607 (M 2096893 L L) (M 2096893 L L)) (M
  1572607 (M 2096893 L L) (M 2096893 L L))) (M 1048573 (M 1572607 (D L) (D L)) (M 1572607 (D L) L))) (M 1048447
  (M 1572607 L L) (M 1572607 L L))))) (M 262111 (M 524221 (M 524287 (M 1048573 (M 1572607 (D L) L) (M 1572607 L
  L)) (D L)) (M 524287 (M 1048573 (M 1572607 L L) (M 1572607 L L)) (D L))) (D (M 524287 (M 1048447 L L) (M
  1048447 L L))))) (M 149503 (M 262111 (M 524221 (M 524287 (M 1048573 (M 1572607 L L) (M 1572607 L L)) (D L)) (M
  524287 (D L) (D L))) (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D L) (D L))))) (D (M 131071 (M
  149503 (M 152671 (M 262111 (D L) (D L)) (M 262111 (D L) (D L))) (M 152671 (M 262111 (D L) (D L)) (M 262111 (D
  L) (D L)))) (M 149503 (M 152671 (M 262111 (D L) (D L)) (M 262111 (D L) (D L))) (M 152671 (M 262111 (D L) L) (M
  262111 (D L) (D L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_56 : chk 257 c_56 [8191,6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [24571,16381,11743,9343,7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 24571 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_57 : T :=
  M 9343 (M 11743 U (D (M 24571 (M 38167 (W 76333 [157] (B 76333 U (M 131071 U (D (D (M 524287 U (M 786271 U (W
  1572541 [331] (D (D (D L))))))))))) (W 76333 [157] (M 131071 (M 152671 (D (M 524287 (M 786271 (M 1048573 (W
  2097145 [331] L) (W 2097145 [331] L)) (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L))) (M 786271 (W
  1572541 [331] L) (W 1572541 [331] L)))) (W 305341 [421] (M 524287 (M 786271 (M 1048573 L L) (M 1048573 L L))
  (M 786271 L L)))) (M 152671 (D (M 524287 (M 786271 L L) L)) (W 305341 [421] (M 524287 (M 786271 L L) L))))))
  (M 38167 (M 76333 (M 131071 (D (D (M 524287 (W 1048573 [313] L) (W 1048573 [313] L)))) (D (D L))) (M 131071 (D
  (D L)) (D L))) (D (M 131071 (M 152671 (D L) (W 305341 [421] L)) (M 152671 (D L) (W 305341 [421] L)))))))) (M
  11743 (D (M 24571 (M 30367 (W 60733 [157] (B 60733 U (D (M 131071 (D (D (M 524287 (M 786271 (W 1048573 [881]
  (B 1048573 (D (M 4194271 L L)) (D (M 4194271 L L)))) (W 1048573 [881] (B 1048573 (D (M 4194271 L L)) (D L))))
  (M 786271 (W 1572541 [881] (D L)) (W 1572541 [881] L))))) (D (D (M 524287 (M 786271 (W 1048573 [881] (B
  1048573 L L)) (W 1048573 [881] (B 1048573 L L))) (M 786271 L L)))))))) (W 60733 [157] (D (M 131071 (M 149503
  (D (W 524287 [211] (B 524287 L L))) (D (W 524287 [211] (B 524287 L L)))) (M 149503 (D L) (D L)))))) (M 30367
  (M 60733 (D (M 131071 (D (D L)) (D L))) (D (M 131071 (D L) (D L)))) (D (D (M 131071 (M 149503 (D L) (D L)) (M
  149503 L L))))))) (D (M 24571 (M 30367 (W 60733 [157] (B 60733 (D L) (D L))) (M 38167 (W 76333 [157] (B 76333
  (M 131071 (M 149503 L L) L) (M 131071 L L))) (W 76333 [157] (M 131071 L L)))) (M 30367 (M 60733 (D L) (D L))
  (M 38167 (D L) (D L))))))
set_option maxHeartbeats 20000000 in
theorem hc_57 : chk 257 c_57 [6143,367,73,37,23,19,13,7,5,11,31,43,61,257] [8191,7591,5693,1663,733,383,311,191,137,127,103,47,17,3] 8191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_58 : T :=
  M 7591 (M 8191 (M 8807 U (M 11743 U (M 16381 (D (W 60727 [181] (B 60727 (W 121453 [197] (B 121453 U (M 131071
  U (W 262141 [421] (M 393143 (M 524287 (M 1048573 (D (D (W 8388577 [1019] (D L)))) (D (D (W 8388577 [1019]
  L)))) (D (D (D L)))) (M 524287 (M 728723 (M 1048573 (W 2097145 [233] (D (D L))) (W 2097145 [233] (D L))) (M
  786431 (M 1048573 (W 2097145 [233] (D (D L))) (W 2097145 [233] (D L))) (M 1048573 (W 2097145 [233] (D L)) (W
  2097145 [233] (M 3145721 L L))))) (M 728723 (D (W 2914889 [233] L)) (M 786431 (D (W 3145721 [233] L)) (D (W
  3145721 [233] L)))))))))) (W 121453 [197] (M 131071 (W 242911 [421] (B 242911 (M 393143 (M 524287 (M 1048573
  (D (M 4194271 L L)) (D L)) (D (D L))) (M 524287 (M 786431 (M 1048573 (W 2097145 [233] (M 4194271 L L)) (W
  2097145 [233] L)) (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L))) (M 786431 (D L) (D L)))) (M 393143 (M
  524287 (W 1048573 [229] (B 1048573 (D L) (D L))) (W 1048573 [229] L)) (M 524287 (M 786431 (W 1048573 [229] (B
  1048573 (W 2097145 [233] L) (W 2097145 [233] L))) (W 1048573 [229] (B 1048573 (W 2097145 [233] L) (W 2097145
  [233] L)))) (M 786431 (W 1572861 [229] L) (W 1572861 [229] L)))))) (W 242911 [421] (B 242911 (M 393143 (M
  524287 (D L) (D L)) (M 524287 (M 786431 (M 1048573 L L) (M 1048573 L L)) (M 786431 L L))) (M 393143 (M 524287
  (W 1048573 [229] L) L) (M 524287 (M 786431 L L) L))))))))) (D (M 60727 (W 121453 [197,227] (B 121453 (M 131071
  (M 196583 (D L) (W 262111 [421] (B 262111 (D L) (D L)))) (M 196583 L (W 262111 [421] (B 262111 L L)))) (M
  131071 (M 196583 (D L) (W 262111 [421] (B 262111 L L))) (M 196583 L L)))) (W 121453 [197,227] (M 131071 (M
  196583 L L) (M 196583 L L)))))))) (M 8807 (D (D (M 35227 (M 60727 (M 121453 (M 131071 (D (D L)) (D L)) (M
  131071 (D L) (D L))) (D (M 131071 (M 242911 L L) L))) (M 60727 (D L) (D L))))) (M 11743 (D (D (M 60727 (M
  70457 (M 121453 L L) (W 121453 [197] (B 121453 L L))) (M 70457 (M 131071 L L) (W 131071 [197] (B 131071 L
  L)))))) (D (D (M 60727 L L)))))) (M 8191 (M 8807 (M 9343 U (M 16381 (M 30367 (W 35227 [181] (B 35227 U (M
  60733 U (D (M 131071 (D (D (M 524287 U (W 1048573 [881] (W 2097145 [233] (M 4194271 (D (M 9018367 (D (M
  33548287 L L)) (D (M 33548287 L L)))) (D (M 9018367 (D (M 33548287 L L)) (D L))))))))) (D (D (M 524287 (W
  1048573 [881] (B 1048573 (W 2097145 [233] (D L)) (W 2097145 [233] L))) (W 1048573 [881] (W 2097145 [233]
  L)))))))))) (W 35227 [181] (B 35227 (D (M 131071 (M 149503 U (D (M 524287 (M 1048573 (M 1127263 (W 2254525
  [233,509] (M 4194271 (D (W 16777081 [541] L)) (D (W 13631383 [541] (B 13631383 L L))))) (W 2254525 [233,509]
  (W 4194271 [103] (B 4194271 (W 8388541 [1559] L) (W 8388541 [1559] L))))) (M 1127263 (W 2254525 [233,509] (M
  4194271 (D L) (D L))) (W 2254525 [233,509] (W 4194271 [103] (B 4194271 (W 8388541 [1559] L) (W 8388541 [1559]
  L)))))) (D (M 1127263 (W 2254525 [233,509] (M 4194271 L L)) (W 2254525 [233,509] (W 4194271 [103] (B 4194271 L
  L)))))))) (M 149503 (D (M 524287 (M 1048573 (M 1127263 (W 2254525 [233,509] (D (D L))) (W 2254525 [233,509] (W
  4509049 [103] L))) (M 1127263 (W 2254525 [233,509] (D L)) (W 2254525 [233,509] (W 4509049 [103] L)))) (D (M
  1127263 (W 2254525 [233,509] L) (W 2254525 [233,509] L))))) (D (M 524287 (M 1048573 (M 1127263 (W 2254525
  [233,509] L) (W 2254525 [233,509] L)) (M 1127263 (W 2254525 [233,509] L) (W 2254525 [233,509] L))) (D L))))))
  (D (M 131071 (M 149503 (D (M 524287 (D L) L)) (D (M 524287 L L))) (M 149503 (D (M 524287 L L)) (D L))))))) (M
  30367 (M 35227 (M 60733 (D (M 131071 (M 262111 (M 524221 (M 524287 (M 1048573 (M 1127263 (D L) (D L)) (M
  1127263 (D L) (D L))) (D (M 1127263 (D L) L))) (M 524287 (M 1048573 (M 1127263 (D L) (D L)) (M 1127263 (D L)
  (D L))) (D L))) (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D L) (D L)))) (D (M 131071 (M
  262111 (D L) (D L)) (M 262111 (D L) L)))) (M 60733 (D (M 131071 (M 262111 (D L) (D L)) (M 262111 L L))) (D (M
  131071 (M 262111 L L) (M 262111 L L))))) (M 35227 (D (M 131071 (M 149503 (M 262111 L L) (M 262111 L L)) (M
  149503 (M 262111 L L) (M 262111 L L)))) (D (M 131071 (M 149503 (M 262111 L L) L) L)))))) (M 9343 (M 11743 (M
  16381 U (D (D (M 70457 (M 131071 (W 262111 [421] (B 262111 U (D (M 524287 U (M 851863 (M 1127311 U (W 2254621
  [331] (M 4194271 (W 8388541 [269,953] (D (D L))) (W 8388541 [269,953] (D (D L)))))) (M 1048447 (M 1127311 (W
  2096893 [331] (B 2096893 U (D (M 4194271 U (D (M 9018487 U (M 13631383 U (W 27262765 [4007] (D (W 67108351
  [109] (B 67108351 (M 109038487 (W 218076973 [11171] (W 306151423 [3229] (B 306151423 (M 536866807 (W
  1073733613 [109,233] L) (W 1073733613 [109,233] L)) (M 536866807 (W 1073733613 [109,233] L) (W 1073733613
  [109,233] L))))) (M 109051903 (W 218103805 [11171] (M 306151423 (M 536866807 (W 1073733613 [109,233,547] L) (W
  1073733613 [109,233,547] L)) (M 536866807 (W 1073733613 [109,233,547] L) (W 1073733613 [109,233,547] L)))) (W
  218103805 [11171] (M 306151423 (W 536866807 [277] (B 536866807 (W 1073733613 [109,233] L) (W 1073733613
  [109,233] L))) (W 536866807 [277] (B 536866807 L L)))))) (M 109038487 (W 218076973 [11171] (W 306151423 [3229]
  (B 306151423 (W 612302845 [109,233] L) (W 612302845 [109,233] L)))) (M 109051903 (W 218103805 [11171] (M
  306151423 (W 612302845 [109,233] L) (W 612302845 [109,233] L))) (W 218103805 [11171] (M 306151423 (W 612302845
  [109,233,277] L) (W 612302845 [109,233,277] L)))))))))))))))) (W 2096893 [331] (B 2096893 (M 3663763 (M
  4194271 U (D (D (D (D L))))) (M 4194271 (W 8388541 [269] (D (D (M 33554167 (W 67108333 [109] (M 72147967 (M
  109051903 L L) (M 109051903 L L))) (W 67108333 [109] L))))) (W 8388541 [269] (M 13631383 (D (D L)) (D (D
  L)))))) (M 3663763 (M 4194271 (D (D (D L))) (D (D (D L)))) (M 4194271 (W 8388541 [269] (D (W 33554161 [4007]
  L))) (W 8388541 [269] (M 13631383 (D L) (W 27262765 [4007] L)))))))) (M 1127311 (W 2254621 [331] (M 4194271 (D
  (M 9018487 (W 18036973 [1531] (W 33554167 [4241] (B 33554167 L L))) (W 18036973 [1531] (M 33554167 L L)))) (D
  (M 9018487 (M 13631383 (W 27262765 [1531,4241] L) (W 27262765 [1531,4241] L)) (M 13631383 L (W 27262765 [1531]
  L)))))) (W 2254621 [331] (M 3663763 (M 4194271 (D (W 16777081 [1531] L)) (D L)) (M 4194271 (W 8388541 [269] (W
  16777081 [1531] L)) (W 8388541 [269] L))))))))))) (W 262111 [421] (B 262111 (M 524221 (M 524287 (M 1048573 (M
  1127311 (W 2254621 [331] (D (D (M 9018487 U (W 18036973 [1447] (D (W 72147889 [109] (M 109051903 (W 218103805
  [11171] (M 306151423 (W 612302845 [109,233] L) (W 612302845 [109,233] L))) (W 218103805 [11171] (M 306151423
  (M 436206367 L L) (M 436206367 L L))))))))))) (W 2254621 [331] (M 3663763 (D (D (W 29310097 [1447] L))) (W
  7327525 [269] (D (W 29310097 [1447] L)))))) (M 1127311 (W 2254621 [331] (D (D (M 9018487 (W 16777183
  [557,1447] (B 16777183 (W 33554365 [4241] L) L)) (W 16777183 [557,1447] (B 16777183 L L)))))) (W 2254621 [331]
  (M 3663763 (D (D L)) (W 7327525 [269] (W 14655049 [557] L)))))) (D (M 1127311 (W 2254621 [331] (D L)) (W
  2254621 [331] (M 3663763 L L))))) (M 524287 (M 1048573 (M 1127311 (W 2254621 [331] (D (W 9018481 [137] L))) (W
  2254621 [331] (M 3663763 (D L) (W 7327525 [269] L)))) (M 1127311 (W 2254621 [331] (D (W 9018481 [137] L))) (W
  2254621 [331] (M 3663763 L (W 7327525 [269] L))))) (D (M 1127311 (W 2254621 [331] (D L)) (W 2254621 [331]
  L))))) (D (M 524287 (M 851863 (M 1048573 (M 1127311 (W 2254621 [331] (D L)) (W 2254621 [331] L)) (M 1127311 (W
  2254621 [331] L) (W 2254621 [331] L))) (M 1048447 (M 1048573 (M 1127311 (W 2096893 [331] (B 2096893 (D L) (D
  L))) (W 2096893 [331] (B 2096893 (M 3663763 L L) (M 3663763 L L)))) (M 1127311 (W 2096893 [331] (B 2096893 (D
  L) (D L))) (W 2096893 [331] (B 2096893 (M 3663763 L L) (M 3663763 L L))))) (M 1048573 (M 1127311 (W 2254621
  [331] (D L)) (W 2254621 [331] L)) (M 1127311 (W 2254621 [331] L) (W 2254621 [331] L))))) (M 851863 (M 1127311
  (W 2254621 [331] L) (W 2254621 [331] L)) (M 1048447 (M 1127311 (W 2096893 [331] (B 2096893 L L)) (W 2096893
  [331] (B 2096893 L L))) (M 1127311 (W 2254621 [331] L) (W 2254621 [331] L))))))))) (W 131071 [197,227] (B
  131071 (M 196583 (W 393165 [211,421] (M 524287 (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L)) (D (W
  2097145 [331] L)))) (W 262111 [421] (B 262111 (W 524221 [211,277] (B 524221 (M 524287 (M 563663 (M 1048573 (W
  2097145 [331] (M 4194271 L L)) (W 2097145 [331] (M 4194271 L L))) (W 786431 [131] (B 786431 (M 1048573 (W
  2097145 [331] (M 4194271 L L)) (W 2097145 [331] (M 4194271 L L))) (M 896927 (M 1048573 (D (M 3587707 L L)) (D
  (M 3587707 L L))) (W 1048573 [673] (B 1048573 (W 2097145 [331,467] (M 3587711 L L)) (W 2097145 [331,467] (M
  3145721 L L)))))))) (M 563663 (D (W 2254649 [331] L)) (W 786431 [131] (B 786431 (W 1572861 [331] (D L)) (M
  896927 (D L) (W 1793853 [331,467,673] L)))))) (M 524287 (M 563663 (M 1048573 (W 2097145 [331] (M 4194271 L L))
  (W 2097145 [331] L)) (W 786431 [131] (B 786431 (M 1048573 (W 2097145 [331] (M 4194271 L L)) (W 2097145 [331]
  L)) (M 896927 (M 1048573 (D L) (D L)) (W 1048573 [673] (B 1048573 (W 2097145 [331,467] L) (W 2097145 [331,467]
  L))))))) (M 563663 (D (W 2254649 [331] L)) (W 786431 [131] (B 786431 (W 1572861 [331] L) (M 896927 (D L) (W
  1793853 [331,467,673] L)))))))) (W 524221 [211,277] (M 524287 (M 563663 (M 851863 (M 1048573 (W 2097145 [331]
  L) (W 2097145 [331] L)) (M 1048447 (M 1048573 (W 2096893 [331] (B 2096893 L L)) (W 2096893 [331] (B 2096893 L
  L))) (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L)))) (W 786431 [131] (B 786431 (M 851863 (M 1048573 (W
  2097145 [331] L) (W 2097145 [331] L)) (M 1048447 (M 1048573 (W 2096893 [331] (B 2096893 L L)) (W 2096893 [331]
  (B 2096893 L L))) (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L)))) (M 851863 (M 896927 (M 1048573 (D L)
  (D L)) (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L))) (M 896927 (M 1048447 (M 1048573 (M 2096893 L L) (M
  2096893 L L)) (M 1048573 (D L) (D L))) (W 1048447 [673] (B 1048447 (M 1048573 (W 2096893 [331,467] (B 2096893
  L L)) (W 2096893 [331,467] (B 2096893 L L))) (M 1048573 (W 2097145 [331,467] L) (W 2097145 [331,467]
  L))))))))) (M 563663 (M 851863 (W 1703725 [331] L) (M 1048447 (W 2096893 [331] L) L)) (W 786431 [131] (B
  786431 (M 851863 (W 1703725 [331] L) (M 1048447 (W 2096893 [331] L) (W 2096893 [331] L))) (M 851863 (M 896927
  L (W 1793853 [331] L)) (M 896927 (M 1048447 L L) (W 1048447 [673] (B 1048447 (W 2096893 [331,467] L)
  L)))))))))))) (M 196583 (W 393165 [211,421] (M 524287 (D L) (D L))) (W 262111 [421] (B 262111 (W 524221
  [211,277] (B 524221 (M 524287 (M 563663 (M 1048573 (W 2097145 [331] L) L) (W 786431 [131] (B 786431 (M 1048573
  (W 2097145 [331] L) (W 2097145 [331] L)) (M 896927 (M 1048573 L L) (W 1048573 [673] (B 1048573 (W 2097145
  [331,467] L) L)))))) (M 563663 (D L) (W 786431 [131] (B 786431 (W 1572861 [331] L) L)))) (M 524287 (M 563663
  (M 1048573 L L) (W 786431 [131] (B 786431 (M 1048573 L L) (M 896927 L L)))) (M 563663 (D L) (W 786431 [131] (B
  786431 L L)))))) (W 524221 [211,277] (M 524287 (M 563663 (M 851863 L L) (W 786431 [131] (B 786431 L L))) (M
  563663 L (W 786431 [131] (B 786431 L L)))))))))))))) (M 16381 (D (W 38167 [181] (B 38167 (M 76333 (W 131071
  [197] (B 131071 (W 262141 [421] (M 393143 U (W 524287 [277] (B 524287 U (W 786431 [313] (B 786431 U (M 896927
  U (W 1793853 [331] (W 3587705 [233] (M 3587711 (M 4194271 (D (M 9770623 (D (M 33548287 (M 33554167 (W 67108333
  [397] L) (W 67108333 [397] L)) (M 33554167 (D L) (D L)))) (D (M 33548287 (M 33554167 (W 67108333 [397] L) (W
  67108333 [397] L)) L)))) (D (M 9770623 (D (M 33548287 L L)) (D (M 33548287 L L))))) (M 4194271 (W 7327967
  [163] (B 7327967 (D (D L)) (M 9770623 (D (M 33548287 L L)) (D (M 29311871 L L))))) (W 7327967 [163,1873] (B
  7327967 (D (D L)) (M 9770623 (D L) (D L))))))))))))))) (W 262141 [421] (M 393143 (M 524287 (W 1048573 [313] (B
  1048573 (W 2097145 [331] (D L)) (W 2097145 [331] (D L)))) (W 1048573 [313] (W 2097145 [331] L))) (W 524287
  [277] (B 524287 (W 786431 [313] (B 786431 (M 1048573 (W 2097145 [233,331] (D L)) (W 2097145 [233,331] (D L)))
  (M 896927 (M 1048573 (W 2097145 [233] (M 3587707 L L)) (W 2097145 [233] (M 3587707 L L))) (M 1048573 (W
  2097145 [233,331] (M 3587711 L L)) (W 2097145 [233,331] (M 3145721 L L)))))) (W 786431 [313] (B 786431 (W
  1572861 [331] (W 3145721 [233] L)) (M 896927 (D L) (W 1793853 [331] L)))))))))) (W 131071 [197] (B 131071 (W
  262141 [421] (M 393143 (M 524287 (M 1048573 (W 2097145 [331] L) (W 2097145 [331] L)) (D (W 2097145 [331] L)))
  (W 524287 [277] (B 524287 (M 786431 (M 1048573 (W 2097145 [233,331] L) (W 2097145 [233,331] L)) (M 896927 (M
  1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (W 1048573 [461] (B 1048573 (W 2097145 [233,331] L) (W
  2097145 [233,331] L))))) (M 786431 (W 1572861 [331] L) (M 896927 (D L) (W 1793853 [331,461] L))))))) (W 262141
  [421] (M 393143 (M 524287 (D L) (D L)) (W 524287 [277] (B 524287 (M 786431 L L) (M 786431 L L)))))))) (M 57251
  (D (M 131071 (M 229003 (D (M 524287 (D L) (D L))) (D (M 524287 (D L) (D L)))) (M 229003 (D L) (D L)))) (W
  114501 [197] (M 131071 (M 152671 (W 305341 [421] (M 393143 L (W 524287 [277] (B 524287 L L)))) (W 305341 [421]
  (M 393143 L (W 524287 [277] (B 524287 L L))))) (M 152671 (W 305341 [421] L) (W 305341 [421] L)))))))) (D (M
  38167 (M 76333 (W 131071 [197,227] (B 131071 (M 196583 (D L) (W 262111 [421] (B 262111 L L))) (M 196583 L L)))
  (W 131071 [197,227] (B 131071 (M 196583 L L) (M 196583 L L)))) (M 57251 (D L) (W 114501 [197,227] (M 131071 (M
  152671 L (M 196583 L L)) L))))))) (M 11743 (M 16381 (M 28031 (W 56061 [181] (D (M 131071 (D (W 524281 [211] (M
  524287 (D L) (D L)))) (D (W 524281 [211] L))))) (M 30367 (W 60733 [181] (B 60733 (M 70457 (M 131071 U (D (D (M
  524287 (M 1048573 (M 1127311 (W 2254621 [233] (D (W 9018481 [673] L))) (W 2254621 [233] (D L))) (M 1127311 (W
  2254621 [233] (D L)) (W 2254621 [233] (D L)))) (D (M 1127311 (W 2254621 [233] L) (W 2254621 [233] L))))))) (W
  131071 [197] (B 131071 (W 262141 [421] (M 393143 (M 524287 (M 1048573 (D L) (D L)) (D (D L))) (M 524287 (M
  563663 (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)) (M 786431 (M 1048573 (W 2097145 [233] L) (W 2097145
  [233] L)) (M 1048573 (W 2097145 [233] L) (W 2097145 [233] L)))) (M 563663 (D L) (M 786431 (D L) (D L)))))) (W
  262141 [421] (M 393143 (M 524287 (D L) (D L)) (M 524287 (M 563663 (M 1048573 L L) (M 786431 (M 1048573 L L)
  L)) (M 563663 L (M 786431 L L)))))))) (M 70457 (M 131071 (D (D (M 524287 (W 1048573 [881] (B 1048573 (M
  1127311 (W 2254621 [233] L) (W 2254621 [233] L)) (M 1127311 (W 2254621 [233] L) L))) (W 1048573 [881] L)))) (D
  (D L))) (W 131071 [197] (B 131071 (M 182201 (D (M 524287 (D L) L)) (W 364401 [421] (M 393143 (M 524287 (W
  1048573 [881] L) L) (M 524287 (M 563663 L (M 786431 L L)) L)))) (M 182201 (D L) (W 364401 [421] L))))))) (W
  60733 [181] (M 70457 (M 131071 (M 149503 (D (M 524287 L L)) (D L)) (M 149503 (D L) (D L))) (W 131071 [197] (B
  131071 (M 149503 (W 299005 [421] L) (W 299005 [421] L)) (M 149503 (W 299005 [421] L) (W 299005 [421] L))))))))
  (M 28031 (D (D (M 131071 (M 262111 L L) L))) (M 30367 (M 60733 (M 70457 (M 131071 (M 262111 L L) (M 262111 L
  L)) (W 131071 [197,227] (B 131071 (M 196583 L L) (M 196583 L L)))) (M 70457 (M 131071 (M 262111 L L) L) (W
  131071 [197,227] (B 131071 (M 182201 L L) L)))) (D (M 70457 (M 131071 L L) (W 131071 [197,227] (B 131071 L
  L))))))) (M 16381 (M 28031 (W 38167 [181] (B 38167 (M 76333 (M 131071 (D L) L) (M 131071 (D L) L)) (D (M
  131071 L L)))) (M 30367 (W 60733 [181] (B 60733 (W 121465 [197] L) (W 121465 [197] L))) (W 38167 [181] (B
  38167 (M 76333 (W 131071 [197] (B 131071 L L)) (W 131071 [197] (B 131071 L L))) (M 57251 (D L) (W 114501 [197]
  L)))))) (M 28031 (M 38167 (D L) (D L)) (M 30367 (M 60733 (W 121465 [197,227] L) (W 121465 [197,227] L)) (M
  38167 (D L) (M 57251 L (W 114501 [197,227] L))))))))) (M 8807 (M 9343 (D (M 35227 (D (M 131071 (W 262141 [421]
  L) L)) (D (M 131071 L L)))) (D (M 30367 (M 35227 (M 60733 L L) (M 60733 L L)) (M 35227 (D L) (D L))))) (M 9343
  (M 11743 (D (D (M 70457 (M 131071 L L) (W 131071 [197] (B 131071 L L))))) (D (M 38167 (D L) (M 57251 L L))))
  (M 11743 (D (M 28031 (D L) (M 30367 (D L) (D L)))) (D (M 28031 (M 38167 L L) (M 30367 (D L) (M 38167 L
  L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_58 : chk 257 c_58 [367,73,37,23,19,13,7,5,11,31,43,61,257] [6143,5693,1663,733,383,311,191,137,127,103,47,17,3] 6143 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_59 : T :=
  M 383 (D (M 1471 U (M 1531 U (M 1663 U (D (M 4783 (M 8191 (M 9343 (M 16381 U (W 32761 [127] (D (M 98047 (M
  131071 U (W 262111 [157] (B 262111 U (D (M 524287 (M 612223 U (M 1048447 (M 1048573 U (W 2096893 [331] (B
  2096893 U (D (D (D (M 16777183 (D (D L)) (D (D L))))))))) (M 1048573 (W 2097145 [331] (D (D (W 16777153 [1531]
  (D (D L)))))) (W 2097145 [331] (D (D (W 16777153 [1531] L))))))) (M 612223 (M 1048447 (W 2096893 [331] (B
  2096893 (D (D (D (D (D (D (D L))))))) (D (D (D (D L)))))) (W 2096893 [331] (D (D L)))) (M 1048447 (W 2096893
  [331] (B 2096893 (D (D L)) (D (D L)))) (W 2096893 [331] (D L))))))))) (M 131071 (M 262111 (W 524221 [173] (B
  524221 U (M 524287 U (M 612223 (W 1224445 [331] (M 1568767 U (D (M 4194271 (W 8388541 [137] (D (M 25100287 U
  (W 33554167 [761] (B 33554167 U (D (W 134216665 [131] (W 268433329 [229] (M 306151423 (M 401554051 (W
  803108101 [233] (W 1606216201 [6577] L)) (W 803108101 [127,233,5197] (W 1606216201 [6577] L))) (M 401554051 (W
  803108101 [233] L) (W 803108101 [127,233,5197] L))))))))))) (W 8388541 [137] (D (M 25100287 (W 50200573 [761]
  (B 50200573 (M 67108351 (D L) (D L)) (M 67108351 (D L) L))) (W 50200573 [761] (M 67108351 L L))))))))) (W
  1224445 [331] (M 1568767 (D (M 4194271 (W 8388541 [137] (D L)) (W 8388541 [137] (D L)))) (D (M 4194271 (W
  8388541 [137] (D L)) (W 8388541 [137] L))))))))) (W 524221 [173] (M 524287 (M 612223 (M 1048447 (M 1048573 (W
  1568767 [331] (B 1568767 U (M 2096893 U (D (M 4194271 (D (D (M 25100287 U (M 33554167 U (D (W 134216665 [131]
  (W 268433329 [229] (M 306151423 (W 612302845 [127,233] (D L)) (W 612302845 [127,233] (W 1224605689 [26261]
  L)))))))))) (D (D (M 25100287 (M 50200573 (M 67108351 (D L) (D L)) (M 67108351 (D L) (D L))) (D (M 67108351 L
  L)))))))))) (W 1568767 [331] (B 1568767 (M 2096893 (D (M 4194271 U (D (D (M 16777183 (D (M 50200543 (M
  67108351 (D (D (M 306151423 U (M 536866807 (W 1073733613 [233] (W 2147467225 [6577] (M 2147483647 (W
  4294967293 [21407] (W 8589934585 [1129,9241] (D (W 34359738337 [33773] (D (D L)))))) (W 4294967293 [21407] (W
  8589934585 [1129] (D (W 34359738337 [33773] L))))))) (W 1073733613 [233] (W 2147467225 [6577] (M 2147483647 (W
  4294967293 [21407] (W 8589934585 [761,1129,9241] (D L))) (W 4294967293 [21407] (W 8589934585 [761,1129]
  L))))))))) (D (D (M 306151423 (W 612302845 [233] (W 1224605689 [8941] L)) (W 612302845 [233] (W 1224605689
  [8941] L)))))) (M 67108351 (D (D (M 306151423 (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233] L)) (M
  536866807 (W 1073733613 [233] L) (W 1073733613 [233] L))))) (D (D (M 306151423 (W 612302845 [233] L) (W
  612302845 [233] L))))))) (D (M 50200543 (M 67108351 (D (D L)) (D (D L))) (M 67108351 (D (D L)) (D (D
  L)))))))))) (D (M 4194271 (D (D (M 16777183 (M 33554167 (M 50200543 (D L) (D L)) (M 50200543 (D L) (D L))) (M
  33554167 (M 50200543 (D L) (D L)) (M 50200543 (D L) L))))) (D (D (M 16777183 (D L) (D L))))))) (M 2096893 (D
  (M 4194271 (D (D (M 16777183 (M 25100287 (M 33554167 (M 50200573 L L) (M 50200573 L L)) (M 33554167 (D L) (D
  L))) (M 25100287 (M 33554167 (M 50200573 L L) (M 50200573 L L)) (M 33554167 (D L) L))))) (D (D (M 16777183 (M
  25100287 (D L) L) (M 25100287 L L)))))) (D (M 4194271 (D (D L)) (D (D L)))))))) (M 1048573 (W 1568767 [331] (B
  1568767 (D (M 4194271 (D (W 16777081 [1531] (D (M 33554167 (M 50200543 (D L) (D L)) (M 50200543 (D L) L)))))
  (D (W 16777081 [1531] (D L))))) (D (M 4194271 (D (W 16777081 [1531] L)) (D (W 16777081 [1531] L)))))) (W
  1568767 [331] (B 1568767 (D (M 4194271 (D (W 16777081 [1531] L)) (D (W 16777081 [1531] L)))) (D (M 4194271 (D
  L) (D L))))))) (M 1048447 (M 1048573 (W 1568767 [331] (B 1568767 (M 2096893 (D (M 4194271 (D (D (D L))) (D (D
  (D L))))) (D (M 4194271 (D (D L)) (D (D L))))) (M 2096893 (D (M 4194271 (D (D L)) (D (D L)))) (D (M 4194271 (D
  (D L)) (D (D L))))))) (W 1568767 [331] (B 1568767 (M 2096893 (D (M 4194271 (D (D L)) (D (D L)))) (D (M 4194271
  (D L) (D L)))) (M 2096893 (D (M 4194271 (D L) (D L))) (D (M 4194271 (D L) (D L))))))) (M 1048573 (W 1568767
  [331] (B 1568767 (D (M 4194271 (D L) (D L))) (D (M 4194271 (D L) (D L))))) (W 1568767 [331] (B 1568767 (D (M
  4194271 (D L) (D L))) (D (M 4194271 (D L) (D L)))))))) (M 612223 (M 1048447 (W 1568767 [331] (B 1568767 (M
  2096893 (D (M 4194271 (D L) (D L))) (D (M 4194271 (D L) (D L)))) (M 2096893 (D (M 4194271 (D L) (D L))) (D (M
  4194271 (D L) (D L)))))) (W 1568767 [331] (B 1568767 (D (M 4194271 (D L) L)) (D (M 4194271 L L))))) (M 1048447
  (W 1568767 [331] (B 1568767 (M 2096893 (D L) (D L)) (M 2096893 (D L) (D L)))) (W 1568767 [331] (B 1568767 (D
  L) (D L)))))))) (M 262111 (W 524221 [173] (B 524221 (M 524287 (M 612223 (M 1048573 (W 1568767 [331] (B 1568767
  (D (D L)) (D (D L)))) (W 1568767 [331] (B 1568767 (D (D L)) (D (D L))))) (M 1048573 (W 1568767 [331] (B
  1568767 (D (D L)) (D L))) (W 1568767 [331] (B 1568767 (D L) (D L))))) (M 612223 (W 1224445 [331] (M 1568767 (D
  L) (D L))) (W 1224445 [331] (M 1568767 (D L) (D L))))) (M 524287 (M 612223 (M 1048573 (W 1568767 [331] (B
  1568767 (D (D L)) (D L))) (W 1568767 [331] (B 1568767 (D L) (D L)))) (M 1048573 (W 1568767 [331] (B 1568767 (D
  L) (D L))) (W 1568767 [331] (B 1568767 (D L) (D L))))) (M 612223 (W 1224445 [331] (M 1568767 (D L) L)) (W
  1224445 [331] (M 1568767 L L)))))) (W 524221 [173] (M 524287 (M 612223 (M 1048447 (M 1048573 (W 1568767 [331]
  (B 1568767 (M 2096893 L L) (M 2096893 L L))) (W 1568767 [331] (B 1568767 (M 2096893 L L) (M 2096893 L L)))) (M
  1048573 (W 1568767 [331] (B 1568767 (D L) (D L))) (W 1568767 [331] (B 1568767 L L)))) (M 1048447 (M 1048573 (W
  1568767 [331] (B 1568767 (M 2096893 L L) L)) (W 1568767 [331] (B 1568767 L L))) (M 1048573 (W 1568767 [331] (B
  1568767 L L)) (W 1568767 [331] (B 1568767 L L))))) (M 612223 (M 1048447 (W 1568767 [331] (B 1568767 L L)) L)
  (M 1048447 L L)))))))))) (M 16381 (W 32761 [127] (W 65521 [181] (M 98047 (M 131071 (M 149503 (W 299005 [157]
  (M 524287 L L)) (W 299005 [157] (M 524287 L L))) (M 149503 (W 299005 [157] L) (W 299005 [157] L))) (M 131071
  (M 149503 (D (W 524287 [173] (B 524287 L L))) (D L)) (M 149503 (D L) (D L)))))) (W 32761 [127] (D (M 98047 (M
  131071 (M 149503 L L) L) (M 131071 L L)))))) (M 9343 (D (W 37369 [127] (D L))) (D (W 37369 [127] (D L))))) (M
  7591 (M 8191 (M 16381 (W 32761 [127] (W 60727 [181] (B 60727 (M 94207 (M 98047 (M 121453 (M 131071 (W 262141
  [157] L) (W 262141 [157] L)) L) (M 121453 L L)) (M 98047 (M 121453 L L) (M 121453 L L))) (M 94207 (M 98047 (M
  131071 L L) L) L)))) (W 32761 [127] (M 60727 (M 94207 L L) L))) (D (W 32761 [127] L))) (M 8191 (M 9343 (M
  16381 (W 32761 [127] (W 65521 [181] (M 76543 (M 98047 L L) (M 94207 L L)))) (W 32761 [127] (D L))) (M 16381 (W
  26863 [127] (B 26863 (W 53725 [181] L) (M 30367 (W 60733 [181] L) (W 60733 [181] L)))) (W 26863 [127] (B 26863
  (D L) (M 30367 (D L) (D L)))))) (M 9343 (D (W 37369 [127] L)) (D (W 26863 [127] (B 26863 L L)))))))))))) (D (M
  1103 (M 1663 (D (D L)) (D (D L))) (M 1471 (M 1663 (D (M 6143 (M 8191 (M 9343 (M 16381 L L) (M 16381 L L)) L)
  (M 8191 (M 9343 L L) L))) (D (M 5693 L L))) (M 1663 (M 2207 (D (M 8191 L L)) (D (M 6143 L L))) (M 2207 (D L)
  (D L))))))
set_option maxHeartbeats 20000000 in
theorem hc_59 : chk 257 c_59 [73,37,23,19,13,7,5,11,31,43,61,257] [367,311,191,137,127,103,47,17,3] 367 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_60 : T :=
  M 127 U (M 137 U (M 191 (M 367 U (D (M 823 (M 1471 U (D (D (M 8191 (M 16381 (D (W 60901 [107,113,181] (B 60901
  L L))) (D L)) (D (D L)))))) (M 1471 (D (D (M 7621 (M 8191 (M 15241 (M 16381 (D L) L) L) (M 15241 L L)) (M 8191
  (M 13183 (M 16381 (D L) L) (M 16381 L L)) (M 13183 L L))))) (D (D (M 7621 L L))))))) (M 367 (M 383 (M 733 (M
  823 U (M 1531 U (D (D (M 7621 (M 8191 (M 15241 U (M 16381 U (W 32761 [127] (D (M 98047 (M 131071 (W 243871
  [157] (B 243871 (M 262111 (M 487741 L L) (M 487741 L L)) (M 262111 (D L) (D L)))) (W 243871 [157] (B 243871 (M
  262111 (M 487741 L L) (M 487741 L L)) (M 262111 (D L) L)))) (M 131071 (M 243871 (M 262111 (W 487741 [173] (B
  487741 L L)) (W 487741 [173] (B 487741 L L))) (M 262111 (W 524221 [173] L) (W 524221 [173] L))) (M 243871 L
  L))))))) (M 15241 (W 30481 [127] (D (M 98047 L L))) (W 30481 [127] (D L)))) (M 8191 (M 13183 (M 16381 (W 32761
  [127] (W 65521 [181] (M 98047 (W 131071 [263] (B 131071 (W 216967 [157] (B 216967 (D (W 524287 [293] (B 524287
  (D L) L))) (D (M 524287 (M 867871 L L) L)))) (W 216967 [157] (B 216967 (D L) (D L))))) (W 131071 [263] (B
  131071 (M 216967 (W 433933 [173] L) (W 433933 [173] L)) (M 216967 (W 433933 [173] L) (W 433933 [173] L)))))))
  (W 32761 [127] (D (M 98047 (W 131071 [263] (B 131071 (W 216967 [157] (B 216967 L L)) (W 216967 [157] (B 216967
  L L)))) (W 131071 [263] (B 131071 (M 216967 L L) L)))))) (M 16381 (W 32761 [127] (W 65521 [181] (M 98047 (M
  121951 L L) (M 121951 L L)))) (W 32761 [127] (D (M 98047 L L))))) (M 13183 (W 26365 [127] (D L)) (W 26365
  [127] (D L))))))))) (M 823 (M 1531 U (D (D (M 8191 (M 11743 (M 16381 (W 32761 [127] (W 60901 [181] (B 60901 (M
  98047 L L) (M 98047 L L)))) (W 32761 [127] (M 60901 L L))) (M 16381 (W 32761 [127] (W 60901 [181] (B 60901 L
  L))) (W 32761 [127] (M 60901 L L)))) (M 11743 (D (W 46969 [127] L)) (D (W 46969 [127] L))))))) (M 1531 (M 3061
  (M 6121 (M 7621 (M 8191 (M 11743 (M 12241 (M 15241 (M 16381 U (M 24481 (D (D (M 131071 U (W 262111 [151] (B
  262111 (M 524221 U (M 524287 U (D (W 2097145 [127] (D (W 8388577 [137] (M 12534271 (D L) (D L)))))))) (D (M
  524287 (M 1048447 (M 1048573 (W 2096893 [127] (B 2096893 (D (D (M 12534271 (D (D (D L))) (D (D L))))) (D (D (M
  12534271 (D L) (D L)))))) (W 2096893 [127] (B 2096893 (D (D (M 12534271 L L))) (D (D L))))) (M 1048573 (W
  2097145 [127] (D (D L))) (W 2097145 [127] (D (D L))))) (M 1048447 (W 2096893 [127] (B 2096893 (D L) (D L))) (W
  2096893 [127] (D L)))))))))) (D (D (M 97927 (M 131071 (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D
  L) (D L))) (D L)) (M 262111 (D L) (D L))) (M 131071 (M 262111 (M 391711 (M 524221 L L) (M 524221 L L)) (M
  391711 (M 524287 L L) L)) (M 262111 (M 391711 L L) (M 391711 L L)))))))) (M 16381 (M 24481 (W 48961 [181] (D
  (M 131071 (W 243871 [151] (B 243871 U (D (M 524287 U (W 1048573 [127] (W 2097145 [233] (M 3901951 (M 4194271
  (D (M 12534271 (D L) (D L))) (D (M 12534271 L L))) (M 4194271 (D (M 12534271 L L)) (D (M 12534271 L
  L)))))))))) (W 243871 [151] (B 243871 (M 487741 (M 524287 (M 1048573 (W 2097145 [233] (D (D (M 12534271 (D (M
  33548287 (W 67096573 [1567] (W 134193145 [397] (M 249723391 (W 499446781 [1009] L) (W 499446781 [1009] L))))
  (W 67096573 [1567] (D (W 249723391 [1381] (B 249723391 L L)))))) (D (M 33548287 (W 67096573 [1567] (W
  134193145 [397] L)) (W 67096573 [1567] (D L)))))))) (W 2097145 [233] (D (D (M 12534271 (M 16777183 L L) (M
  16777183 L L)))))) (D (W 2097145 [233] (D L)))) (M 524287 (M 1048573 (W 2097145 [233,479] (D (D L))) (W
  2097145 [233,479] (D (D L)))) (D (W 2097145 [233,479] (D L))))) (D (M 524287 (W 1048573 [127] (B 1048573 (W
  2097145 [233] (M 3901951 L L)) (W 2097145 [233] L))) (W 1048573 [127] (W 2097145 [233] L))))))))) (W 48961
  [181] (D (M 97927 (M 131071 (M 243871 (M 487741 (M 524287 (D L) (D L)) (M 524287 (D L) L)) (D L)) (M 243871 (D
  L) (D L))) (M 131071 (M 243871 (M 391711 (M 487741 L L) L) (M 391711 L L)) (M 243871 (M 391711 L L) L)))))) (M
  24481 (D (D (M 131071 (W 243871 [151] (B 243871 L L)) (W 243871 [151] (B 243871 L L))))) (D (D (M 97927 (M
  131071 (M 243871 L L) L) (M 131071 (M 243871 L L) L))))))) (M 15241 (M 16381 (D (W 65521 [181] (D (M 131071 (D
  L) (D L))))) (D (D (D L)))) (M 16381 (D (W 65521 [181] (D L))) (D (D L))))) (M 12241 (M 15241 (M 16381 (M
  24481 (W 48961 [181] (D (M 131071 (W 262141 [151] (D (M 524287 (D L) (D L)))) (W 262141 [151] (D L))))) (W
  48961 [181] (D (M 97927 (M 131071 (D (D L)) (D L)) (M 131071 (D L) (D L)))))) (M 24481 (D (D (M 131071 (W
  262111 [151] (B 262111 L L)) (W 262111 [151] (B 262111 L L))))) (D (D L)))) (M 16381 (M 24481 (W 48961 [181]
  (D (M 131071 (W 243871 [151] (B 243871 L L)) L))) (W 48961 [181] (D L))) (M 24481 (D (D L)) (D (D L))))) (M
  15241 (M 16381 (D (W 65521 [181] (D L))) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D (D L)))))) (M 11743 (M
  12241 (M 15241 (M 24481 (D (D L)) (D (D L))) (M 24481 (D (D L)) (D L))) (M 15241 (D (D L)) (D (D L)))) (M
  12241 (M 15241 (M 24481 (D L) (D L)) (M 24481 (D L) (D L))) (M 15241 (D L) (D L))))) (M 8191 (M 11743 (M 12241
  (M 13183 (M 16381 (M 24481 (W 48961 [181] (D (W 131071 [263] (B 131071 (W 262141 [151] (D L)) (W 262141 [151]
  L))))) (W 48961 [181] (D (M 97927 (W 131071 [263] (B 131071 (D L) (D L))) (W 131071 [263] (B 131071 (D L) (D
  L))))))) (M 24481 (D (D (W 131071 [263] (B 131071 (W 262111 [151] (B 262111 L L)) L)))) (D (D L)))) (M 16381
  (M 24481 (W 48961 [181] (D (M 121951 L L))) (W 48961 [181] (D L))) (M 24481 (D (D L)) (D (D L))))) (M 13183 (M
  16381 (D (W 65521 [181] (W 131041 [263] L))) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D (D L))))) (M 12241
  (M 13183 (M 16381 (M 24481 (W 48961 [181] (D L)) (W 48961 [181] (D L))) (M 24481 (D (D L)) (D (D L)))) (M
  16381 (M 24481 (W 48961 [181] (D L)) (W 48961 [181] (D L))) (M 24481 (D L) (D L)))) (M 13183 (M 16381 (D (W
  65521 [181] L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D (D L)))))) (M 11743 (M 12241 (M 13183 (M 24481 (D
  L) (D L)) (M 24481 (D L) (D L))) (M 13183 (D (D L)) (D (D L)))) (M 12241 (M 13183 (M 24481 (D L) (D L)) (M
  24481 (D L) (D L))) (M 13183 (D L) (D L)))))) (M 7621 (M 8191 (M 11743 (M 15241 (M 16381 (D (W 65521 [181] L))
  (D (D L))) (M 16381 (D (W 65521 [181] L)) (D (D L)))) (M 15241 (M 16381 (D (W 65521 [181] L)) (D L)) (M 16381
  (D L) (D L)))) (M 11743 (M 15241 (D L) (D L)) (M 15241 (D L) (D L)))) (M 8191 (M 11743 (M 13183 (M 16381 (D (W
  65521 [181] L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D L))) (M 13183 (M 16381 (D L) (D L)) (M 16381 (D
  L) (D L)))) (M 11743 (M 13183 (D L) (D L)) (M 13183 (D L) (D L)))))) (D (M 7621 (M 8191 (M 11743 (M 15241 (M
  16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 15241 (M 16381 (D L) (D L)) (M 16381 (D L) L))) (M 11743 (M 15241
  L L) L)) (M 8191 (M 11743 (M 13183 (M 16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 13183 (M 16381 (D L) (D L))
  (M 16381 (D L) L))) (M 11743 (M 13183 (D L) L) (M 13183 L L)))))) (D (D (M 7621 L L)))))) (M 443 (M 733 (M 823
  U (D (D (D (M 8191 (M 13183 (M 16381 (M 28351 (W 56701 [181] L) (W 56701 [181] L)) (M 28351 L L)) (M 16381 (M
  28351 L L) (M 28351 L L))) (M 13183 (D L) (D L))))))) (M 823 (D (D (D (M 8191 (M 11743 (M 16381 (M 28351 L L)
  (M 28351 L L)) (M 16381 (M 28351 L L) (M 28351 L L))) (M 11743 (D L) (D L)))))) (D (D (D L))))) (M 617 (M 733
  (D (M 2467 (M 4933 (M 8191 (M 16381 (D L) (D L)) (D L)) (M 8191 (D L) (D L))) (D (M 8191 (M 9871 (M 16381 L L)
  (M 16381 L L)) L)))) (D (M 2467 (D L) (D L)))) (M 733 (M 823 (M 887 (D (D (M 3547 (D (M 8191 (M 16381 (D (W
  65521 [181] (D L))) (D (D (D L)))) (D (D (D L))))) (D (M 8191 (M 16381 (D L) (D L)) (D (D L))))))) (D (D (M
  4397 (M 8191 (D L) L) (M 4937 (M 8191 (D L) L) (M 6143 (M 8191 (D L) L) (M 7103 L L))))))) (M 887 (D (D (M
  3547 (D L) (D L)))) (D (D (M 4397 L L))))) (M 823 (M 887 (D (D (M 3547 (D L) (D L)))) (D (D (M 4937 L L)))) (M
  887 (D (D L)) (D (D L)))))))) (M 383 (D (M 823 (M 1471 (M 1531 (M 3061 (M 6121 (M 8191 (M 12241 L L) (M 12241
  L L)) (M 8191 (D L) L)) (D (M 8191 L L))) (D (D L))) (M 1531 (M 3061 (D L) (D L)) (D (D L)))) (M 1471 (M 1531
  (M 3061 (D L) (D L)) (D (D L))) (M 1531 (M 3061 (D L) (D L)) (D L))))) (M 443 (M 823 (M 1471 (D (D L)) (D L))
  (M 1471 (D L) (D L))) (M 617 (D (M 1471 (M 2467 L L) (M 2467 L L))) (M 823 (M 887 (M 1471 (D L) (D L)) (M 1103
  (D L) (M 1471 (D L) (M 2207 L L)))) (M 887 (M 1471 (D L) (D L)) (M 1103 (D L) (M 1471 (D L) (M 2207 L
  L)))))))))))
set_option maxHeartbeats 20000000 in
theorem hc_60 : chk 257 c_60 [103,37,23,19,13,7,5,11,31,43,61,257] [73,47,17,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_61 : T :=
  D (D (M 547 U (D (M 1663 (D (D (M 8191 (M 9397 (M 16381 (M 18793 (W 37585 [181] L) L) (M 18793 L L)) (M 16381
  (D L) (D L))) (M 9397 (D L) (D L))))) (M 3301 (D (M 8191 (D L) L)) (M 3847 (D (M 8191 (D L) L)) (D (M 8191 (M
  9397 L (M 15391 L L)) L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_61 : chk 257 c_61 [137,127,37,23,19,13,7,5,11,31,43,61,257] [103,73,47,17,3] 137 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_62 : T :=
  M 367 (M 733 U (D (M 1663 (D (D (M 8191 (M 9397 (M 11743 U (M 16381 U (M 18793 U (D (D (M 131071 (W 262111
  [131] (B 262111 (W 524221 [257] L) (W 524221 [257] L))) (W 262111 [131] (B 262111 (W 524221 [257] L) (W 524221
  [257] L))))))))) (M 11743 (M 16381 (D (W 37591 [181] (B 37591 U (D (W 131071 [109] (B 131071 (W 262141 [131]
  (M 388111 U (M 524287 U (W 1048573 [181] (M 1270531 (W 2541061 [233] (B 2541061 (W 4194271 [113] (B 4194271 (D
  (W 16777081 [113,179,359] (M 33548287 U (M 33554167 U (W 66572383 [211,241] (B 66572383 (W 133144765 [61,887]
  (W 266289529 [229] (D (W 889837567 [233] (B 889837567 (W 1779675133 [613] L) (W 1779675133 [613] L)))))) (W
  133144765 [61,887] (W 153976831 [229,1381] (B 153976831 (D (W 615907321 [233,10771] (D L))) (D (W 615794551
  [233] (B 615794551 L L)))))))))))) (D (W 16777081 [113,179,359] (M 33292033 (M 33548287 (W 67096573 [241] (W
  134193145 [61,397,887] L)) (W 67096573 [241] L)) (M 33548287 (W 67096573 [211,241] (W 67108351 [397] (B
  67108351 (W 134216701 [61,887] L) (W 134216701 [61,887] L)))) (W 66572383 [211,241] (B 66572383 L L)))))))) (W
  4194271 [113] (B 4194271 (D (W 16777081 [61,113,179,359] (M 33548287 (M 33554167 (W 40656991 [211] (B 40656991
  (W 81313981 [61,241,397] L) (W 81313981 [61,241,397] L))) (W 40656991 [211] (B 40656991 (W 81313981
  [61,241,397] L) (W 81313981 [61,241,397] L)))) (M 33554167 (W 40656991 [211] (B 40656991 (W 66572383 [241] (B
  66572383 L L)) (W 66572383 [241] (B 66572383 L L)))) (W 40656991 [211] (B 40656991 L L)))))) (D (W 16777081
  [61,113,179,359] (M 33292033 L L))))))) (M 1689607 (W 3379213 [233] (W 4194271 [251] (B 4194271 (D (W 16777081
  [359] (W 33548287 [1129] (B 33548287 L L)))) (D (W 16777081 [359] (W 33548287 [1129] (B 33548287 L L))))))) (W
  3379213 [233] (M 3405823 (W 4194271 [113] (B 4194271 (D (W 16777081 [113,179,359] (W 33548287 [1129] (B
  33548287 L L)))) (D (W 16777081 [113,179,359] L)))) (W 4194271 [113] (B 4194271 (M 6758431 (D (W 27033721
  [359,2113] L)) (W 13516861 [179] (W 27033721 [113,359] L))) (M 6758431 (D L) (W 13516861 [179] L))))))))))))
  (W 262141 [131] (M 388111 (M 524287 (M 776221 (W 1048573 [181] (B 1048573 (W 2097145 [233] (M 3405823 (W
  6811645 [103] (D L)) (W 6811645 [103] L))) (W 2097145 [233] (M 3405823 (W 6811645 [103] L) (W 6811645 [103]
  L))))) (W 1048573 [181] (B 1048573 (W 2097145 [233] (M 3104887 (M 3405823 (M 6209773 L L) (M 6209773 L L)) (M
  3405823 (D L) (D L)))) (W 2097145 [233] (M 3104887 (M 3405823 (M 6209773 L L) (M 6209773 L L)) (M 3405823 (D
  L) (D L))))))) (M 776221 (W 1552441 [181] (W 3104881 [233] L)) (W 1552441 [181] (W 3104881 [233] L)))) (M
  524287 (W 1048573 [181] (B 1048573 (M 1270531 (W 2541061 [233] (B 2541061 (W 5082121 [113] L) (W 5082121 [113]
  L))) (M 1689607 (W 3379213 [233] L) (W 3379213 [233] L))) (M 1270531 (W 2541061 [233] L) (M 1689607 (W 3379213
  [233] L) (W 3379213 [233] L))))) (W 1048573 [181] (M 1270531 (W 2541061 [233] L) (M 1689607 L (W 3379213 [233]
  L))))))))))))) (D (M 37591 (M 75181 (M 131071 (W 262111 [131] (B 262111 (M 524221 (M 524287 (M 1048573 (M
  1270531 L (M 2405791 L L)) (M 1270531 L L)) (D L)) (M 524287 (M 1048573 (M 1270531 L L) (M 1270531 L L)) (D
  L))) (D (M 524287 (M 1048447 L L) (M 1048447 L L))))) (W 262111 [131] (B 262111 (M 524221 (M 524287 (D L) (D
  L)) (M 524287 (D L) (D L))) (D L)))) (M 131071 (W 262111 [131] (B 262111 (D L) (D L))) (W 262111 [131] (B
  262111 (D L) (D L))))) (D (W 131071 [109] (B 131071 (W 262111 [131] (B 262111 (M 388111 L L) (M 388111 L L)))
  (W 262111 [131] (B 262111 L L)))))))) (M 16381 (D (W 37591 [181] (B 37591 (M 75181 (M 131071 (W 262141 [131]
  (W 524281 [257] L)) (W 262141 [131] L)) (M 131071 (W 262141 [131] (W 524281 [257] L)) (W 262141 [131] L))) (D
  (M 108631 (M 131071 (W 262141 [131] L) (W 262141 [131] L)) (W 131071 [109] (B 131071 (W 262141 [131] L) (W
  262141 [131] L)))))))) (D (M 37591 (M 75181 (M 131071 (W 262111 [131] (B 262111 L L)) L) (M 131071 (W 262111
  [131] (B 262111 L L)) L)) (D (M 108631 L L))))))) (M 9397 (M 11743 (M 18793 (D (D (M 131071 (M 150343 (W
  300685 [131] (M 524287 (D L) (D L))) (W 300685 [131] (M 524287 (D L) (D L)))) (M 150343 (W 300685 [131] (M
  524287 (D L) L)) (W 300685 [131] (M 524287 L L)))))) (D (D (M 131071 (W 262141 [131] L) (W 262141 [131] L)))))
  (M 18793 (D (D (M 131071 L L))) (D (D L)))) (M 11743 (D (M 37591 (D L) (D L))) (D (M 37591 (D L) (D L))))))))
  (M 3301 (D (M 8191 (M 11743 (M 16381 (M 26407 (W 52813 [181] L) (W 52813 [181] L)) (M 26407 (D L) (D L))) (M
  16381 (M 26407 (W 52813 [181] L) (W 52813 [181] L)) (M 26407 (D L) (D L)))) (M 11743 (D (M 26407 (D L) L)) (D
  L)))) (M 3847 (D (M 8191 (M 11743 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (D L) (D L))) (M 11743 (D
  L) (D L)))) (D (M 8191 (M 9397 (M 9931 (M 11743 (M 16381 (M 18793 (M 19861 (W 39721 [181] (D L)) (W 39721
  [181] L)) (M 19861 (W 39721 [181] L) (W 39721 [181] L))) (M 18793 (M 19861 (D L) (D L)) (M 19861 (D L) (D
  L)))) (M 16381 (M 18793 (M 19861 (W 39721 [181] L) (W 39721 [181] L)) (M 19861 (W 39721 [181] L) (W 39721
  [181] L))) (M 18793 (M 19861 (D L) (D L)) (M 19861 (D L) (D L))))) (M 11743 (M 16381 (M 18793 (W 37585 [181]
  L) (W 37585 [181] L)) (M 18793 (D L) (D L))) (M 16381 (M 18793 (W 37585 [181] L) (W 37585 [181] L)) (M 18793
  (D L) (D L))))) (M 9931 (M 11743 (M 16381 (M 19861 (W 37591 [181] (B 37591 L L)) (W 37591 [181] (B 37591 L
  L))) (M 19861 (M 37591 L L) (M 37591 L L))) (M 16381 (M 19861 (W 37591 [181] (B 37591 L L)) (W 37591 [181] (B
  37591 L L))) (M 19861 (M 37591 L L) (M 37591 L L)))) (M 11743 (M 15391 (M 16381 (M 30781 L L) (M 30781 L L))
  (M 16381 (D L) (D L))) (M 15391 (M 16381 (M 30781 L L) (M 30781 L L)) (M 16381 (D L) (D L)))))) (M 9397 (M
  9931 (M 11743 (M 18793 L L) (M 18793 L L)) (M 11743 (M 18793 (D L) L) (M 18793 L L))) (M 9931 (M 11743 (M
  19861 L L) (M 19861 L L)) (M 11743 (M 15391 (D L) (D L)) (M 15391 L (D L)))))))))))) (D (D (M 1471 (M 1663 (D
  (D L)) (M 3301 (D L) (M 3847 (D L) (D L)))) (M 1663 (D (D L)) (M 3301 (D L) (M 3847 L (M 4783 L L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_62 : chk 257 c_62 [191,127,37,23,19,13,7,5,11,31,43,61,257] [137,103,73,47,17,3] 191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_63 : T :=
  M 367 (M 733 (D (D (D (M 8191 (M 9397 L (M 16381 L L)) L)))) (D (D (D L)))) (D (D (M 1471 (D L) (D L))))
set_option maxHeartbeats 20000000 in
theorem hc_63 : chk 257 c_63 [311,127,37,23,19,13,7,5,11,31,43,61,257] [191,137,103,73,47,17,3] 311 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_64 : T :=
  M 18793 U (M 24481 U (W 48961 [181] (D (M 97927 (M 131071 U (D (D (M 524287 (M 1048573 (W 2097145 [233,1103]
  (W 3405823 [313] (B 3405823 (M 4811263 (D (D (M 33548287 L L))) (D (D L))) (M 4811263 (D (D L)) (D (D L))))))
  (W 2097145 [233,1103] (W 3405823 [313] (B 3405823 (M 4811263 (D (M 16777183 L L)) (D L)) (M 4811263 (D L) (D
  L)))))) (D (W 2097145 [233,1103] (W 3405823 [313] (B 3405823 (M 4811263 L L) (M 4811263 L L))))))))) (M 131071
  (D (M 391711 (M 524287 (M 783421 (M 1048573 U (W 2097145 [233,1103] (W 3405823 [313] (B 3405823 (M 4194271 (M
  4811263 (M 6267367 U (D (M 16777183 (M 33548287 (M 33554167 (W 67108333 [397] (W 134216665 [1777] (D (M
  384303103 (W 768606205 [233,1289,2269] (W 1073733343 [1483] (B 1073733343 (D (M 2147483647 (D (W 8589934585
  [9241] L)) (D L))) (D (M 2147483647 (D L) (D L)))))) (W 768606205 [233,1289,2269] (W 1073733343 [1483] (B
  1073733343 (D (M 2147483647 (D L) (D L))) (D (M 2147483647 (D L) (D L)))))))))) (W 67108333 [397] (W 134216665
  [1777] (W 268433329 [229] (M 384303103 (W 768606205 [233,1289,2269] L) (W 768606205 [233,1289,2269] L)))))) (M
  33554167 (D (W 134216665 [1381,1777] (D (M 384303103 (W 768606205 [233,1289,2269] L) (W 768606205
  [233,1289,2269] L))))) (D (W 134216665 [1381,1777] (W 268433329 [229] L))))) (M 33548287 (M 33554167 (W
  67108333 [397] (W 134216665 [1777] (D L))) (W 67108333 [397] (W 134216665 [1777] (W 268433329 [229] L)))) (M
  33554167 (D (W 134216665 [1381,1777] (D L))) (D (W 134216665 [1381,1777] (W 268433329 [229] L)))))))) (M
  6267367 (D (W 16777183 [449] (B 16777183 (M 33548287 (M 33554167 (W 67108333 [397] (D (M 200555743 (M
  384303103 L L) (M 384303103 L L)))) (W 67108333 [397] (D (W 200555743 [229] (B 200555743 (M 384303103 L L) (M
  384303103 L L)))))) (M 33554167 (D (W 134216665 [1381] (M 200555743 (M 384303103 L L) (M 384303103 L L)))) (D
  (W 134216665 [1381] (W 200555743 [229] (B 200555743 L L)))))) (M 33548287 (M 33554167 (W 67108333 [397] (D (M
  200555743 L L))) (W 67108333 [397] (D L))) (M 33554167 (D (W 134216665 [1381] L)) (D (W 134216665 [1381]
  L))))))) (D (M 16777183 (M 33548287 (M 33554167 (W 67108333 [397] (W 134216665 [1777] L)) (W 67108333 [397] (W
  134216665 [1777] L))) (M 33554167 (D (W 134216665 [1381,1777] L)) (D L))) (M 33548287 (M 33554167 (W 67108333
  [397] L) (W 67108333 [397] L)) (M 33554167 (D L) (D L))))))) (M 4811263 (M 6267367 (D (W 16777183 [449] (B
  16777183 (M 33548287 (D (W 67108351 [397] (B 67108351 (D (M 200555743 L L)) (D (M 200555743 L L))))) (D (M
  67108351 (W 134216701 [1381] (M 200555743 L L)) (W 134216701 [1381] L)))) (M 33548287 (D (W 67108351 [397] (B
  67108351 (D L) (D L)))) (D (M 67108351 (W 134216701 [1381] L) (W 134216701 [1381] L))))))) (D (M 16777183 (M
  33548287 (D L) (D L)) (M 33548287 (D L) (D L))))) (M 6267367 (D (W 16777183 [449] (B 16777183 (M 33548287 (D
  L) (D L)) (M 33548287 (D L) (D L))))) (D (M 16777183 (M 33548287 (D L) (D L)) (M 33548287 L L)))))) (M 4194271
  (M 4811263 (M 6267367 (D (W 16777183 [449] (B 16777183 (M 33548287 (M 33554167 (W 54493183 [2383] (B 54493183
  (W 108986365 [397] (M 200555743 L L)) (W 108986365 [397] (M 200555743 L L)))) (W 54493183 [2383] (B 54493183
  (W 108986365 [397] (W 200555743 [229] (B 200555743 L L))) (W 108986365 [397] L)))) (M 33554167 (W 54493183
  [2383] (B 54493183 (D (W 200555743 [1381] (B 200555743 L L))) (D L))) (W 54493183 [2383] (B 54493183 (D L) (D
  L))))) (M 33548287 (M 33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [397] L) (W 108986365 [397] L))) (W
  54493183 [2383] (B 54493183 (W 108986365 [397] L) (W 108986365 [397] L)))) (M 33554167 (W 54493183 [2383] (B
  54493183 (D L) (D L))) (W 54493183 [2383] (B 54493183 (D L) (D L)))))))) (D (M 16777183 (M 33548287 (M
  33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [397,1777] L) (W 108986365 [397,1777] L))) (W 54493183
  [2383] (B 54493183 (W 108986365 [397,1777] L) L))) (M 33554167 (W 54493183 [2383] (B 54493183 (W 108986365
  [1777] L) L)) (W 54493183 [2383] (B 54493183 L L)))) (M 33548287 (M 33554167 (W 54493183 [2383] (B 54493183 L
  L)) (W 54493183 [2383] (B 54493183 L L))) (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W 54493183 [2383]
  (B 54493183 L L))))))) (M 6267367 (D (W 16777183 [449] (B 16777183 (M 33548287 (M 33554167 (W 54493183 [2383]
  (B 54493183 L L)) (W 54493183 [2383] (B 54493183 L L))) (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W
  54493183 [2383] (B 54493183 L L)))) (M 33548287 (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W 54493183
  [2383] (B 54493183 L L))) (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W 54493183 [2383] (B 54493183 L
  L))))))) (D (M 16777183 (M 33548287 L L) (M 33548287 L L))))) (M 4811263 (M 6267367 (D (W 16777183 [449] (B
  16777183 (M 33548287 (W 54493183 [2383] (B 54493183 L L)) (W 54493183 [2383] (B 54493183 L L))) (M 33548287 (W
  54493183 [2383] (B 54493183 L L)) (W 54493183 [2383] (B 54493183 L L)))))) (D (M 16777183 (M 33548287 L L) (M
  33548287 L L)))) (M 6267367 (D (W 16777183 [449] (B 16777183 (M 33548287 L L) (M 33548287 L L)))) (D (M
  16777183 (M 33548287 L L) (M 33548287 L L)))))))))) (M 1048573 (W 2097145 [233,1103] (W 3405823 [313,577] (B
  3405823 (M 4194271 (M 4811263 (D (W 19245049 [113] (M 33548287 (M 33554167 (W 67108333 [397] L) (W 67108333
  [397] L)) (M 33554167 (D L) (D L))))) (D (W 19245049 [113] (M 33548287 L L)))) (M 4811263 (D (W 19245049 [113]
  (M 33548287 L L))) (D (W 19245049 [113] (M 33548287 L L))))) (M 4194271 (M 4811263 (D (W 19245049 [113] (M
  33548287 L L))) (D (W 19245049 [113] L))) (M 4811263 (D (W 19245049 [113] L)) (D (W 19245049 [113] L))))))) (W
  2097145 [233,1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (M 4811263 (D (W 16777183 [113] (B 16777183 L
  L))) (D (W 16777183 [113] (B 16777183 L L)))) (M 4811263 (D (W 16777183 [113] (B 16777183 L L))) (D (W
  16777183 [113] (B 16777183 L L))))) (M 4194271 (M 4811263 (D (W 16777183 [113] (B 16777183 L L))) (D L)) (M
  4811263 (D L) (D L)))))))) (M 783421 (W 1566841 [1103] (W 3133681 [233,313] (M 3405823 (M 4194271 (M 4811263
  (M 6267367 (D L) (D L)) (M 6267367 (D L) (D L))) (M 4811263 (M 6267367 (D L) (D L)) (M 6267367 (D L) (D L))))
  (M 4194271 (M 4811263 (M 6267367 (D L) (D L)) (M 6267367 (D L) (D L))) (M 4811263 (M 6267367 (D L) L) (M
  6267367 L L)))))) (W 1566841 [1103] (W 3133681 [233,313] (W 3405823 [577] (B 3405823 (M 4194271 (M 4811263 (D
  L) L) (M 4811263 L L)) (M 4194271 (M 4811263 L L) L))))))) (M 524287 (M 1048573 (W 1566847 [1103] (B 1566847
  (W 3133693 [233,313] (M 3405823 (M 4194271 (M 4811263 (D L) (D L)) (M 4811263 (D L) (D L))) (M 4194271 (M
  4811263 (D L) (D L)) (M 4811263 (D L) (D L))))) (W 3133693 [233,313] (M 3405823 (M 4194271 (M 4811263 (D L) (D
  L)) (M 4811263 (D L) (D L))) (M 4194271 (M 4811263 (D L) (D L)) (M 4811263 (D L) L)))))) (W 1566847 [1103] (B
  1566847 (W 3133693 [233,313] (M 3405823 (M 4194271 (M 4811263 (D L) (D L)) (M 4811263 (D L) L)) (M 4194271 (M
  4811263 (D L) L) (M 4811263 L L)))) (W 3133693 [233,313] (M 3405823 (M 4194271 (M 4811263 L L) L) (M 4194271 L
  L)))))) (D (W 1566847 [1103] (B 1566847 (W 3133693 [233,313] L) (W 3133693 [233,313] L))))))) (D (M 391711 (M
  524287 (M 783421 (M 1048573 (W 2097145 [233,1103] (W 3405823 [313] (B 3405823 L L))) (W 2097145 [233,1103] L))
  (M 1048573 (W 2097145 [233,1103] L) (W 2097145 [233,1103] L))) (M 783421 (W 1566841 [1103] L) (W 1566841
  [1103] L))) (M 524287 (M 1048573 (W 1566847 [1103] (B 1566847 L L)) (W 1566847 [1103] (B 1566847 L L))) (D
  L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_64 : chk 257 c_64 [16381,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [311,191,137,103,73,47,17,3] 16381 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_65 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_65 : chk 257 c_65 [24481,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [16381,311,191,137,103,73,47,17,3] 24481 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_66 : T :=
  M 131071 (M 150343 U (M 262111 (M 524221 U (M 524287 U (D (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M
  4194271 U (W 8388541 [137] (D (W 33554161 [761] (W 50138623 [257] (B 50138623 (M 67108351 (M 110202151 (D L)
  (D L)) (M 110202151 (D L) (D L))) (M 67108351 (M 110202151 (D L) (M 143560981 (D L) (D L))) (M 110202151 (D L)
  (M 143560981 L L))))))))) (M 4194271 (W 8388541 [137] (D (W 33554161 [761] (M 33554167 (W 50138623 [257,2383]
  (B 50138623 (M 54493183 (D (M 110202151 (D L) (D L))) (D (M 110202151 (D L) (D L)))) (M 54493183 (D (M
  110202151 (D L) (M 143560981 L L))) (D (M 110202151 L (M 143560981 L L)))))) (W 50138623 [257,2383] (B
  50138623 (M 54493183 (D (M 110202151 (W 220404301 [229] L) (W 220404301 [229] L))) (D L)) (M 54493183 (D L) (D
  L)))))))) (W 8388541 [137] (D (W 33554161 [761] (W 50138623 [257,2383] (B 50138623 L L)))))))))))) (D (M
  524287 (M 1048447 (M 1048573 (W 2096893 [1103] (B 2096893 U (W 3405823 [313] (B 3405823 (M 4194271 U (D (D (D
  (W 50138623 [257] (B 50138623 (M 67108351 (M 110202151 (D L) (D L)) (M 110202151 (D L) (D L))) (M 67108351 (M
  110202151 (D L) (M 143560981 (D L) (D L))) (M 110202151 (D L) (M 143560981 L (D L)))))))))) (M 4194271 (D (D
  (D (M 33554167 (W 50138623 [257,2383] (B 50138623 (M 54493183 (D (M 110202151 (D L) (D L))) (D (M 110202151 (D
  L) (D L)))) (M 54493183 (D (M 110202151 (D L) (M 143560981 L L))) (D (M 110202151 (D L) (M 143560981 L L))))))
  (W 50138623 [257,2383] (B 50138623 (M 54493183 (D (M 110202151 (W 220404301 [229] L) (W 220404301 [229] L)))
  (D (M 110202151 (W 220404301 [229] L) (W 220404301 [229] L)))) (M 54493183 (D (M 110202151 L (W 143560981
  [229] (B 143560981 L L)))) (D L)))))))) (D (D (D (W 50138623 [257,2383] (B 50138623 L L)))))))))) (W 2096893
  [1103] (B 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D (D (M 16777183 (M 33554167 (W 50138623 [257] (B
  50138623 (D L) (D L))) (W 50138623 [257] (B 50138623 (D L) (D L)))) (M 33554167 (W 50138623 [257] (B 50138623
  (D L) (D L))) (W 50138623 [257] (B 50138623 (D L) (D L))))))) (D (D (M 16777183 (D (W 50138623 [257] (B
  50138623 L L))) (D L))))) (M 4194271 (D (D (M 16777183 (M 33554167 L L) (M 33554167 L L)))) (D (D (M 16777183
  (D L) (D L))))))) (W 3405823 [313] (B 3405823 (M 4194271 (D (D (M 16777183 (M 33554167 L L) (M 33554167 L
  L)))) (D (D (M 16777183 (D L) (D L))))) (M 4194271 (D (D L)) (D (D L)))))))) (M 1048573 (W 2097145 [1103] (W
  3405823 [313] (B 3405823 (M 4194271 (D (W 16777081 [1531] (D L))) (D (W 16777081 [1531] (D L)))) (M 4194271 (D
  (W 16777081 [1531] L)) (D (W 16777081 [1531] L)))))) (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M 4194271
  (D (W 16777081 [1531] L)) (D (W 16777081 [1531] L))) (M 4194271 (D (W 16777081 [1531] L)) (D L))))))) (M
  1048447 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D
  L)))) (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))))) (W 2096893 [1103] (W
  3405823 [313] (B 3405823 (M 4194271 (D L) L) (M 4194271 L L))))))))) (M 150343 (M 262111 (M 524221 U (M 524287
  U (D (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (D (W 9621943 [137] (B 9621943 (D (W 38487769
  [761] (M 50138623 (W 100277245 [211] L) (W 100277245 [211] L)))) (D (W 38487769 [761] (M 50138623 (D L) (D
  L))))))) (D (W 9621943 [137] (B 9621943 (D (W 38487769 [761] L)) (D (W 38487769 [761] L)))))))) (W 2405485
  [1103] (W 3405823 [313] (B 3405823 (D (W 13623289 [137] L)) (D (W 13623289 [137] L))))))))) (D (M 524287 (M
  1048447 (M 1048573 (M 1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 U (D (M 9621943 U (D (D
  (W 50138623 [2383] (B 50138623 (M 54493183 (D (W 217972729 [829] (M 384303103 (W 768606205 [233] L) L))) (D (W
  217972729 [829] (M 384303103 L L)))) (M 54493183 (D (M 143560981 (W 287121961 [829] L) (W 287121961 [829] L)))
  (D (M 143560981 (W 287121961 [829] L) (W 287121961 [829] L)))))))))))) (W 3405823 [313] (B 3405823 (D (M
  9621943 (D (D (M 50138623 (W 100277245 [211] (D L)) (W 100277245 [211] L)))) (D (D (M 50138623 (D L) (D
  L)))))) (D (M 9621943 (D (D L)) (D (D L)))))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 (D (D
  (D L))) (D (D (D L))))) (W 3405823 [313] (B 3405823 (D (D (D L))) (D (D L))))))) (M 1202743 (W 2096893 [1103]
  (B 2096893 (W 3405823 [313] (B 3405823 (D (M 9621943 (M 16777183 (D L) (D L)) (M 16777183 (D L) (D L)))) (D (M
  9621943 (M 16777183 (D L) (D L)) (M 16777183 L L))))) (W 3405823 [313] (B 3405823 (D (M 9621943 (M 16777183 L
  L) (M 16777183 L L))) (D (M 9621943 (M 16777183 L L) (M 16777183 L L))))))) (W 2096893 [1103] (B 2096893 (W
  3405823 [313] (B 3405823 (D (D L)) (D (D L)))) (W 3405823 [313] (B 3405823 (D (D L)) (D (D L)))))))) (M
  1048573 (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (D (M 9621943 (W 19243885 [1531] L) (W
  19243885 [1531] L))) (D (M 9621943 (W 19243885 [1531] L) (W 19243885 [1531] L)))))) (W 2405485 [1103] (W
  3405823 [313] (B 3405823 (D (D L)) (D (D L)))))) (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (D
  (M 9621943 L L)) (D L)))) (W 2405485 [1103] (W 3405823 [313] (B 3405823 (D L) (D L))))))) (M 1048447 (M
  1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 (D L) (D L))) (W 3405823 [313] (B 3405823 (D
  L) (D L))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 (D L) (D L))) (W 3405823 [313] (B
  3405823 (D L) L))))) (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (D L) L))) (W 2405485 [1103] (W
  3405823 [313] (B 3405823 L L)))))))) (M 262111 (M 524221 (M 524287 (M 1048573 (W 2097145 [1103] (W 3405823
  [313] (B 3405823 (D L) (D L)))) (W 2097145 [1103] (W 3405823 [313] (B 3405823 (D L) (D L))))) (D (W 2097145
  [1103] (W 3405823 [313] (B 3405823 L L))))) (M 524287 (M 1048573 (W 2097145 [1103] (W 3405823 [313] (B 3405823
  L L))) (W 2097145 [1103] (W 3405823 [313] (B 3405823 L L)))) (D (W 2097145 [1103] L)))) (D (M 524287 (M
  1048447 (M 1048573 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 L L)) L)) (W 2096893 [1103] (B
  2096893 L L))) (M 1048573 (W 2097145 [1103] L) (W 2097145 [1103] L))) (M 1048447 (W 2096893 [1103] L) (W
  2096893 [1103] L))))))
set_option maxHeartbeats 20000000 in
theorem hc_66 : chk 257 c_66 [97927,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [24481,16381,311,191,137,103,73,47,17,3] 97927 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_67 : T :=
  M 391711 (M 524221 U (M 524287 U (M 783421 (M 1202743 U (W 2405485 [1103] (W 3405823 [313] (B 3405823 U (M
  4194271 U (M 6267367 U (W 12534733 [137] (D (W 50138929 [761,2383] (M 54493183 (M 67108351 (W 134216701 [1777]
  (W 268433401 [6007] L)) (W 134216701 [1777] L)) (M 67108351 (W 134216701 [1777] L) (W 134216701 [1777]
  L)))))))))))) (M 1202743 (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (W 8388541 [137] (M
  9621943 U (W 19243885 [113] (W 33554167 [761] (B 33554167 (D (D (W 268433329 [829] (M 384303103 (W 768606205
  [233,5197] L) (W 768606205 [233,5197] L))))) (D (D (W 268433329 [229,829] (M 384303103 L L))))))))) (W 8388541
  [137] (M 9621943 (W 19243885 [113] (W 38487769 [761] (M 67108351 (W 134216701 [211] L) (W 134216701 [211]
  L)))) (W 19243885 [113] (W 38487769 [761] (M 67108351 L L)))))) (M 4194271 (W 8388541 [137] (M 9621943 (W
  19243885 [113] (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W 108986365
  [211] L))) (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W 108986365 [211] L)))))) (W 19243885 [113]
  (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183 L L)) (W 54493183 [2383] (B 54493183 L L)))))))
  (W 8388541 [137] (M 9621943 (W 19243885 [113] (W 38487769 [761] L)) (W 19243885 [113] (W 38487769 [761]
  L)))))))) (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (W 8388541 [137] (W 16777081 [113] (W
  33554161 [761] L))) (W 8388541 [137] (W 16777081 [113] L))) (M 4194271 (W 8388541 [137] (W 16777081 [113] L))
  (W 8388541 [137] (W 16777081 [113] L)))))))))) (M 524221 (M 524287 (M 1048573 U (M 1202743 U (W 1566847 [1103]
  (B 1566847 U (W 3133693 [313] (M 3405823 U (M 4194271 U (D (W 16777081 [1447] (M 16777183 (W 33554365 [1307]
  (W 54493183 [2383] (B 54493183 (M 67108351 (M 71781223 (D (D (M 536866807 L L))) (M 100278271 (D (W 384303103
  [331,6007] (B 384303103 L L))) (D (W 384303103 [6007] (B 384303103 L L))))) (M 71781223 (D (D L)) (M 100278271
  (D (W 384303103 [331,6007] (B 384303103 L L))) (D (W 384303103 [6007] (B 384303103 L L)))))) (M 67108351 (M
  71781223 (D (D L)) (M 100278271 (D (W 384303103 [331,6007] (B 384303103 L L))) (D (W 384303103 [6007] (B
  384303103 L L))))) (M 71781223 (D (D L)) (M 100278271 (D (W 384303103 [331,6007] (B 384303103 L L))) (D
  L))))))) (W 33554365 [1307] (W 54493183 [2383] (B 54493183 (M 67108351 (M 71781223 (D (D L)) (M 100278271 (D
  L) (D L))) (M 71781223 (D L) (M 100278271 (D L) (D L)))) (M 67108351 (M 71781223 (D L) (M 100278271 (D L) (D
  L))) (M 71781223 (D L) (M 100278271 (D L) (D L))))))))))))))))) (D (M 1202743 (W 1566847 [1103] (B 1566847 (W
  3133693 [313] (M 3405823 (M 4194271 (D (M 9621943 U (W 19243885 [1447] (M 33554167 (D (D (W 268433329 [829] (M
  384303103 (W 768606205 [233] L) (W 768606205 [233] L))))) (D (D (W 268433329 [229,829] L))))))) (D (M 9621943
  (W 19243885 [1447] (D (M 67108351 (W 134216701 [211] L) (W 134216701 [211] L)))) (W 19243885 [1447] (D (M
  67108351 L L)))))) (M 4194271 (D (M 9621943 (W 19243885 [1447] (M 33554167 (W 54493183 [2383] (B 54493183 (W
  108986365 [211] L) (W 108986365 [211] L))) (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W 108986365
  [211] L))))) (W 19243885 [1447] (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W 54493183 [2383] (B
  54493183 L L)))))) (D (M 9621943 (W 19243885 [1447] (D L)) (W 19243885 [1447] (D L))))))) (W 3133693 [313] (M
  3405823 (M 4194271 (D (M 9621943 (W 19243885 [1447] (W 33554167 [1307] (B 33554167 L L))) (W 19243885 [1447]
  (W 33554167 [1307] (B 33554167 L L))))) (D (M 9621943 (W 19243885 [1447] L) (W 19243885 [1447] L)))) (M
  4194271 (D (M 9621943 (W 19243885 [1447] L) (W 19243885 [1447] L))) (D (M 9621943 (W 19243885 [1447] L) (W
  19243885 [1447] L)))))))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 (D (W 16777081
  [1447] (D L))) (D (W 16777081 [1447] L))) (M 4194271 (D (W 16777081 [1447] L)) (D (W 16777081 [1447] L))))) (W
  3133693 [313] (M 3405823 (M 4194271 (D (W 16777081 [1447] L)) (D (W 16777081 [1447] L))) (M 4194271 (D (W
  16777081 [1447] L)) (D L))))))))) (M 524287 (M 1048573 (M 1202743 (W 1566847 [1103] (B 1566847 U (W 3133693
  [313] (M 3405823 U (M 4194271 (W 8388541 [137] (M 9621943 U (D (W 33554167 [761,1307] (B 33554167 (W 54493183
  [2383] (B 54493183 U (M 71781223 U (M 100278271 (W 200556541 [829] (W 384303103 [331] (B 384303103 U (W
  768606205 [233,5197] (W 1073733343 [191] (B 1073733343 (W 2147466685 [167] (M 2147477503 U (M 2147483647 U (W
  2496468991 [631] (B 2496468991 U (D (D (W 19971751921 [1319,10939,74713] (W 24595328287 [62303] (B 24595328287
  (W 49190656573 [131,653] L) (W 49190656573 [131,653,19661] L))))))))))) (W 2147466685 [167] (M 2147477503 (M
  2147483647 (W 2496468991 [631] (B 2496468991 U (W 4992937981 [9241] (D (W 19971751921 [1319,10939,74713] (W
  39943503841 [131,653,62303] (W 51342474751 [19661] (B 51342474751 (W 102684949501 [4549] L) (W 102684949501
  [4549] L))))))))) (W 2496468991 [631] (B 2496468991 (D (D (W 19971751921 [74713] (W 39943503841 [131,157,653]
  L)))) (D (D (W 19971751921 [1319,10939,74713] (W 39943503841 [131,653,62303] L))))))) (M 2147483647 (W
  2496468991 [631] (B 2496468991 (W 4992937981 [9241] (D (W 19971751921 [74713] (W 39943503841 [131,157,653] (M
  51342474751 L L))))) (W 4992937981 [9241] (D (W 19971751921 [1319,10939,74713] (W 24595328287 [62303] (B
  24595328287 L L))))))) (W 2496468991 [631] (B 2496468991 (D (D (W 19971751921 [74713] L))) (D (D (W
  19971751921 [1319,10939,74713] L)))))))))))))) (W 200556541 [829] (M 384303103 (W 768606205 [233,5197] (M
  1073733343 (M 1604452351 (M 2147477503 (M 2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L)) (M
  2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L))) (M 2147477503 (M 2147483647 (W 4294967293 [631] L)
  (W 4294967293 [631] L)) (M 2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L)))) (M 1604452351 (M
  2147477503 (M 2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L)) (M 2147483647 (W 4294967293 [631] L)
  (W 4294967293 [631] L))) (M 2147477503 (M 2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L)) L)))) (W
  768606205 [233,5197] (M 1073733343 (M 1604452351 (W 2147477503 [167] (B 2147477503 L L)) (W 2147477503 [167]
  (B 2147477503 L L))) (M 1604452351 (W 2147477503 [167] (B 2147477503 L L)) L))))))))) (W 54493183 [2383] (B
  54493183 (M 71781223 (W 143562445 [229] (W 287124889 [829] (W 574249777 [233,5197] (D (M 2147477503 L L)))))
  (M 100278271 (W 200556541 [229,829] (W 384303103 [331] (B 384303103 (W 768606205 [233,5197] (W 1537212409
  [191] (M 2147477503 L L))) (W 768606205 [233,5197] (W 1537212409 [191] L))))) (W 200556541 [229,829] (M
  384303103 (W 768606205 [233,5197] (D L)) (W 768606205 [233,5197] (D L)))))) (M 71781223 (W 143562445 [229] (W
  287124889 [829] (W 574249777 [233,5197] (D L)))) (M 100278271 (W 200556541 [229,829] (W 384303103 [331] (B
  384303103 (W 768606205 [233,5197] L) (W 768606205 [233,5197] L)))) (W 200556541 [229,829] (M 384303103 (W
  768606205 [233,5197] L) (W 768606205 [233,5197] L)))))))))))) (W 8388541 [137] (M 9621943 (D (W 38487769
  [761,1307] (W 54493183 [2383] (B 54493183 (M 67108351 (M 71781223 (W 143562445 [211] L) (W 100278271 [211] (B
  100278271 (D L) (D L)))) (M 71781223 (W 143562445 [211] L) (W 100278271 [211] (B 100278271 (D L) (D L))))) (M
  67108351 (M 71781223 (W 143562445 [211] L) (W 100278271 [211] (B 100278271 (D L) (D L)))) (M 71781223 (W
  143562445 [211] L) (W 100278271 [211] (B 100278271 (D L) (D L))))))))) (D (W 38487769 [761,1307] (W 54493183
  [2383] (B 54493183 (M 67108351 (M 71781223 L (M 100278271 L L)) (M 71781223 L L)) (M 67108351 (M 71781223 L L)
  L)))))))))))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 U (W 8388541 [137] (D (W
  33554161 [761] (D (M 67108351 (D L) (D L))))))) (M 4194271 (W 8388541 [137] (D (W 33554161 [761] (M 33554167
  (W 54493183 [2383] (B 54493183 (D L) (D L))) (W 54493183 [2383] (B 54493183 (D L) (D L))))))) (W 8388541 [137]
  (D (W 33554161 [761] (W 54493183 [2383] (B 54493183 L L)))))))) (W 3133693 [313] (M 3405823 (M 4194271 (W
  8388541 [137] (D (W 33554161 [761,1307] L))) (W 8388541 [137] (D (W 33554161 [761,1307] L)))) (M 4194271 (W
  8388541 [137] (D (W 33554161 [761,1307] L))) (W 8388541 [137] (D L)))))))) (M 1202743 (W 1566847 [1103] (B
  1566847 (W 3133693 [313] (M 3405823 (M 4194271 (W 8388541 [137] (M 9621943 U (M 16777183 (W 33554167 [761] (B
  33554167 U (D (D (W 268433329 [229,829] (M 384303103 (W 768606205 [233,5197] (D (M 2147483647 (W 4294967293
  [631] (W 8589934585 [9241] (D (W 34359738337 [131,33773] (W 68719476673 [653] (W 137437872127 [28627] (B
  137437872127 L L))))))) (W 4294967293 [631] (D (D (W 34359738337 [131,33773] L))))))) (W 768606205 [233,5197]
  (D (W 2147483647 [167] (B 2147483647 (M 2296997701 (W 4593995401 [631,9241] (D L)) (W 4593995401 [631,9241] (M
  4992936517 (D L) (W 9985873033 [3583] L)))) (M 2296997701 (W 4593995401 [631] (D L)) (W 4593995401 [631] (M
  4992936517 (D L) (W 9985873033 [3583] L)))))))))))))) (W 33554167 [761] (B 33554167 (D (D (W 268433329 [829]
  (M 384303103 (W 768606205 [233,5197] L) (W 768606205 [233,5197] L))))) (D (D (W 268433329 [229,829] (M
  384303103 L L))))))))) (W 8388541 [137] (M 9621943 (M 16777183 (W 33554365 [761] (M 67108351 (W 134216701
  [211] (D L)) (W 134216701 [211] L))) (W 33554365 [761] (M 67108351 (W 134216701 [211] L) (W 134216701 [211]
  L)))) (M 16777183 (W 33554365 [761] (M 67108351 (D L) (D L))) (W 33554365 [761] (M 67108351 L L)))))) (M
  4194271 (W 8388541 [137] (M 9621943 (M 16777183 (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183
  (W 108986365 [211] (D L)) (W 108986365 [211] (D L)))) (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W
  108986365 [211] L))))) (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W
  108986365 [211] L))) (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W 108986365 [211] L)))))) (M
  16777183 (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183 (D L) (D L))) (W 54493183 [2383] (B
  54493183 (D L) (D L))))) (W 33554167 [761] (B 33554167 (W 54493183 [2383] (B 54493183 (D L) (D L))) (W
  54493183 [2383] (B 54493183 L L))))))) (W 8388541 [137] (M 9621943 (M 16777183 (W 33554365 [761] (W 54493183
  [2383] (B 54493183 L L))) (W 33554365 [761] (W 54493183 [2383] (B 54493183 L L)))) (M 16777183 (W 33554365
  [761] (W 54493183 [2383] (B 54493183 L L))) (W 33554365 [761] L))))))) (W 3133693 [313] (M 3405823 (M 4194271
  (W 8388541 [137] (M 9621943 (M 16777183 (W 33554167 [761,1307] (B 33554167 (D L) L)) (W 33554167 [761,1307] (B
  33554167 L L))) (M 16777183 (W 33554167 [761,1307] (B 33554167 L L)) (W 33554167 [761,1307] (B 33554167 L
  L))))) (W 8388541 [137] (M 9621943 (M 16777183 (W 33554365 [761,1307] L) (W 33554365 [761,1307] L)) (M
  16777183 (W 33554365 [761,1307] L) (W 33554365 [761,1307] L))))) (M 4194271 (W 8388541 [137] (M 9621943 (M
  16777183 (W 33554167 [761,1307] (B 33554167 L L)) (W 33554167 [761,1307] (B 33554167 L L))) (M 16777183 (W
  33554167 [761,1307] (B 33554167 L L)) (W 33554167 [761,1307] (B 33554167 L L))))) (W 8388541 [137] (M 9621943
  (M 16777183 (W 33554365 [761,1307] L) L) (M 16777183 L L)))))))) (W 1566847 [1103] (B 1566847 (W 3133693 [313]
  (M 3405823 (M 4194271 (W 8388541 [137] (D (M 16777183 (W 33554167 [761] (B 33554167 L L)) (W 33554167 [761] (B
  33554167 L L))))) (W 8388541 [137] (D L))) (M 4194271 (W 8388541 [137] (D L)) (W 8388541 [137] (D L))))) (W
  3133693 [313] (M 3405823 (M 4194271 (W 8388541 [137] (D L)) (W 8388541 [137] (D L))) (M 4194271 (W 8388541
  [137] (D L)) (W 8388541 [137] (D L))))))))) (D (M 1202743 (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M
  3405823 (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L)) (M 4194271 (W 8388541 [137] L) (W 8388541 [137]
  L)))) (W 3133693 [313] (M 3405823 (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L)) (M 4194271 (W 8388541
  [137] L) (W 8388541 [137] L)))))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 (W
  8388541 [137] L) (W 8388541 [137] L)) (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L)))) (W 3133693 [313]
  (M 3405823 (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L)) (M 4194271 (W 8388541 [137] L) L)))))))))
set_option maxHeartbeats 20000000 in
theorem hc_67 : chk 257 c_67 [262111,150343,131071,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [97927,24481,16381,311,191,137,103,73,47,17,3] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_68 : T :=
  M 524287 (M 783421 (M 1048447 (M 1048573 (M 1202743 U (W 2096893 [1103] (B 2096893 U (W 3405823 [313] (B
  3405823 U (M 4194271 U (M 6267367 U (D (D (W 50138929 [2383] (M 54493183 (M 67108351 (W 134216701 [1777] (W
  268433401 [6007] L)) (W 134216701 [1777] (W 268433401 [6007] L))) (M 67108351 (W 134216701 [1777] (W 268433401
  [6007] L)) (W 134216701 [1777] L))))))))))))) (M 1202743 (W 2096893 [1103] (B 2096893 U (W 3405823 [313] (B
  3405823 U (M 4194271 (M 6267367 U (M 9621943 U (M 16777183 U (M 33554167 U (W 54493183 [2383] (B 54493183 (W
  108986365 [1777] (W 217972729 [229,829] (M 384303103 (W 768606205 [233,2269] (D (M 2147483647 (W 4294967293
  [631] L) (W 4294967293 [631] L)))) (W 768606205 [233,2269] (D (W 2147483647 [167] (B 2147483647 (W 4294967293
  [631,1951] L) L))))))) (W 108986365 [1777] (W 217972729 [229,829] (M 384303103 (W 768606205 [233,2269] L) (W
  768606205 [233,2269] L)))))))))) (M 6267367 (M 9621943 (W 16777183 [449] (B 16777183 U (D (W 54493183 [2383]
  (B 54493183 U (M 67108351 U (W 134216701 [211] (M 200555743 U (M 384303103 U (W 768606205 [233] (W 1537212409
  [8941] (M 1743768583 (M 2147483647 (W 4294967293 [1951] (W 8588877823 [9241] (B 8588877823 (M 9187960021 (D (D
  L)) (M 14105768437 (D (D L)) (D (W 56423073745 [58549] L)))) (M 9187960021 (D (D L)) (M 14105768437 (D L) (D
  L)))))) (W 4294967293 [1951] (M 8588877823 (M 9187960021 (D L) (M 14105768437 (D L) (D L))) (M 9187960021 (D
  L) (M 14105768437 L L))))) (M 2147483647 (M 2496468991 (W 4992937981 [9241] (M 8588877823 (D (W 34355511289
  [61,157] L)) (D (W 34355511289 [61,157] L)))) (W 4992937981 [1951,9241] (M 6975114247 (M 8588877823 (M
  9187960021 (W 18375920041 [61,41491] L) (W 14105768437 [41491] (B 14105768437 (W 28211536873 [61] L) (W
  28211536873 [61] L)))) (M 9187960021 (W 18375920041 [61,41491] L) (W 14105768437 [41491] (B 14105768437 (W
  28211536873 [61] L) (W 28211536873 [61] L))))) (M 8588877823 (M 9187960021 (W 18375920041 [61,10939] L) (W
  14105768437 [1319,10939] (B 14105768437 (W 28211536873 [61] L) (W 28211536873 [61] L)))) (M 9187960021 (W
  18375920041 [61,10939] L) (W 14105768437 [1319,10939] (B 14105768437 (W 28211536873 [61] L) (W 28211536873
  [61] L)))))))) (M 2496468991 (D (M 8588877823 (D L) (D L))) (W 4992937981 [1951] (M 6975114247 (M 8588877823
  (M 9187960021 (W 18375920041 [61,41491] L) (W 14105768437 [41491] (B 14105768437 L L))) (M 9187960021 (W
  18375920041 [61,41491] L) (W 14105768437 [41491] (B 14105768437 L L)))) (M 8588877823 (M 9187960021 (W
  18375920041 [61,10939] L) (W 14105768437 [1319,10939] (B 14105768437 L L))) (M 9187960021 (W 18375920041
  [61,10939] L) (W 14105768437 [1319,10939] (B 14105768437 L L)))))))))))))))))))) (W 16777183 [449] (B 16777183
  (D (W 54493183 [2383] (B 54493183 (M 67108351 (D (W 200555743 [829] (B 200555743 (M 384303103 (M 536866807 (W
  1073733613 [233] (M 1604445943 (M 2147483647 (W 4294967293 [631] (W 8588877823 [9241] (B 8588877823 (D L) (D
  L)))) (W 4294967293 [631] (M 8588877823 L L))) (M 2147483647 (W 4294967293 [631] (W 8588877823 [9241] (B
  8588877823 L L))) (W 4294967293 [631] (M 8588877823 L L))))) (W 1073733613 [233] (M 1604445943 (M 2147483647
  (W 4294967293 [631] (W 8588877823 [9241] (B 8588877823 L L))) (W 4294967293 [631] L)) (M 2147483647 (W
  4294967293 [631] L) (W 4294967293 [631] L))))) (M 536866807 (W 1073733613 [233] (M 1604445943 (W 2147483647
  [167] (B 2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L))) (W 2147483647 [167] (B 2147483647 (W
  4294967293 [631] L) (W 4294967293 [631] L))))) (W 1073733613 [233] (M 1604445943 (W 2147483647 [167] (B
  2147483647 (W 4294967293 [631] L) (W 4294967293 [631] L))) (W 2147483647 [167] (B 2147483647 (W 4294967293
  [631] L) (W 4294967293 [631] L))))))) (M 384303103 (M 536866807 (W 1073733613 [233] (D (M 2147483647 (W
  4294967293 [631] L) (W 4294967293 [631] L)))) (W 1073733613 [233] (D L))) (M 536866807 (W 1073733613 [233] (W
  2147467225 [167] L)) (W 1073733613 [233] (W 2147467225 [167] L))))))) (D (W 200555743 [829] (B 200555743 (M
  384303103 (W 768606205 [233] (W 1537212409 [8941] L)) (W 768606205 [233] (W 1537212409 [8941] L))) (M
  384303103 (W 768606205 [233] L) (W 768606205 [233] L)))))) (M 67108351 (D (W 200555743 [829] (B 200555743 (M
  384303103 (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233] L)) (M 536866807 (W 1073733613 [233] L) (W
  1073733613 [233] L))) (M 384303103 (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233] L)) (M 536866807 (W
  1073733613 [233] L) (W 1073733613 [233] L)))))) (D (W 200555743 [829] (B 200555743 (M 384303103 (W 768606205
  [233] L) (W 768606205 [233] L)) (M 384303103 (W 768606205 [233] L) (W 768606205 [233] L))))))))) (D (W
  54493183 [2383] (B 54493183 (M 67108351 (D (W 200555743 [829] (B 200555743 (M 384303103 L L) (M 384303103 L
  L)))) (D (W 200555743 [829] (B 200555743 (M 384303103 L L) (M 384303103 L L))))) (M 67108351 (D (W 200555743
  [829] (B 200555743 (M 384303103 L L) L))) (D (W 200555743 [829] (B 200555743 L L)))))))))) (M 9621943 (M
  16777183 (D (W 54493183 [2383] (B 54493183 (M 67108351 (W 134216701 [211,1777] (D L)) (W 134216701 [211,1777]
  (D L))) (M 67108351 (W 134216701 [211,1777] (D L)) (W 134216701 [211,1777] (D L)))))) (D (W 54493183 [2383] (B
  54493183 (M 67108351 (W 134216701 [211,1777] (D L)) (W 134216701 [211,1777] L)) (M 67108351 (W 134216701
  [211,1777] L) (W 134216701 [211,1777] L)))))) (M 16777183 (D (W 54493183 [2383] (B 54493183 (M 67108351 (W
  134216701 [1777] L) (W 134216701 [1777] L)) (M 67108351 (W 134216701 [1777] L) (W 134216701 [1777] L))))) (D
  (W 54493183 [2383] (B 54493183 (M 67108351 (W 134216701 [1777] L) (W 134216701 [1777] L)) (M 67108351 (W
  134216701 [1777] L) (W 134216701 [1777] L))))))))))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B
  3405823 (M 4194271 (M 6267367 U (D (M 16777183 (M 33554167 U (D (W 134216665 [1777] (W 268433329 [229,6007] (M
  384303103 (W 768606205 [233,2269] L) (W 768606205 [233,2269] L)))))) (M 33554167 (D (W 134216665 [1777] (W
  268433329 [6007] (M 384303103 L L)))) (D (W 134216665 [1777] (W 268433329 [229,6007] L))))))) (M 6267367 (D (W
  16777183 [449] (B 16777183 (D (M 67108351 (D (M 200555743 (W 384303103 [6007] (B 384303103 L L)) L)) (D (M
  200555743 L L)))) (D (M 67108351 (D L) (D L)))))) (D (M 16777183 (D (M 67108351 (W 134216701 [1777] L) (W
  134216701 [1777] L))) (D (M 67108351 L L)))))) (M 4194271 (M 6267367 (D (W 16777183 [449] (B 16777183 (M
  33554167 (W 54493183 [2383] (B 54493183 (D (M 200555743 L L)) (D (M 200555743 L L)))) (W 54493183 [2383] (B
  54493183 (D (W 200555743 [229] (B 200555743 L L))) (D (W 200555743 [229] (B 200555743 L L)))))) (M 33554167 (W
  54493183 [2383] (B 54493183 (D L) (D L))) (W 54493183 [2383] (B 54493183 (D L) (D L))))))) (D (M 16777183 (M
  33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [1777] L) (W 108986365 [1777] L))) (W 54493183 [2383] (B
  54493183 (W 108986365 [1777] L) (W 108986365 [1777] L)))) (M 33554167 (W 54493183 [2383] (B 54493183 L L)) (W
  54493183 [2383] (B 54493183 L L)))))) (M 6267367 (D (W 16777183 [449] (B 16777183 (D (W 54493183 [2383] (B
  54493183 L L))) (D (W 54493183 [2383] (B 54493183 L L)))))) (D (M 16777183 (D L) (D L))))))) (W 3405823 [313]
  (B 3405823 (M 4194271 (M 6267367 (D (W 16777183 [449] (B 16777183 (M 33554167 (D L) (D L)) (M 33554167 (D L)
  (D L))))) (D (M 16777183 (M 33554167 (D L) (D L)) (M 33554167 (D L) L)))) (M 6267367 (D (W 16777183 [449] (B
  16777183 (D L) (D L)))) (D (M 16777183 (D L) (D L))))) (M 4194271 (M 6267367 (D (W 16777183 [449] (B 16777183
  (M 33554167 L L) (M 33554167 L L)))) (D (M 16777183 (M 33554167 L L) (M 33554167 L L)))) (M 6267367 (D (W
  16777183 [449] (B 16777183 (D L) (D L)))) (D (M 16777183 (D L) L)))))))))) (M 1048573 (M 1202743 (W 2405485
  [1103] (W 3405823 [313] (B 3405823 U (M 4194271 (M 6267367 U (M 9621943 U (W 19243885 [1531] (M 33554167 U (W
  54493183 [2383] (B 54493183 (W 108986365 [1777] (W 217972729 [229,829] (M 384303103 (W 768606205 [233,2269] (D
  (M 2147477503 (M 2147483647 (W 4294967293 [631,33601] L) (W 4294967293 [631,33601] L)) (M 2147483647 (W
  4294967293 [631,33601] L) (W 4294967293 [631,33601] L))))) (W 768606205 [233,2269] (D (W 2147477503 [167] (B
  2147477503 (M 2147483647 (W 4294967293 [631,33601] L) (W 4294967293 [631,33601] L)) L))))))) (W 108973063
  [1777] (B 108973063 (W 217946125 [229,829] (M 384303103 (W 768606205 [233,2269] (D L)) (W 768606205 [233,2269]
  (D L)))) (W 217946125 [229,829] (M 384303103 (W 768606205 [233,2269] L) (W 768606205 [233,2269] L)))))))))))
  (M 6267367 (M 9621943 (W 19243885 [449,1531] (D (W 54493183 [2383] (B 54493183 U (M 67108351 U (W 108973063
  [211] (B 108973063 U (M 200555743 U (M 384303103 U (W 768606205 [233] (W 1537212409 [8941] (M 1743768583 (M
  2147477503 (M 2147483647 (W 4294967293 [33601] (W 8589934585 [9241] (M 9187960021 (D (D (D (W 147007360321
  [223] L)))) (M 14105768437 (D (D (D L))) (D (D L)))))) (W 4294967293 [33601] (D (M 9187960021 (D (D L)) (M
  14105768437 (D L) (D L)))))) (M 2147483647 (W 4294967293 [33601] (W 8589934585 [9241] (M 9187960021 (D (D L))
  (M 14105768437 (D L) (M 24595328287 L L))))) (W 4294967293 [33601] (D (M 9187960021 (D L) (M 14105768437 L
  L)))))) (M 2147205121 (M 2147477503 (M 2147483647 (M 2496468991 (W 4992937981 [9241] (D (D (W 39943503841
  [157] (W 79887007681 [373] (W 159774015361 [223] (M 274842255487 (W 549684510973 [1511,7591] L) (W
  549684510973 [1511,7591] L)))))))) (W 4992937981 [9241] (M 9187960021 (W 18375920041 [10939] (D (W 73503680161
  [373] L))) (W 14105768437 [1319,10939] (B 14105768437 (D (D L)) (D (W 56423073745 [19661] L))))))) (M
  2496468991 (D (D (D (W 39943503841 [157] L)))) (D (M 9187960021 (W 18375920041 [10939] L) (W 14105768437
  [1319,10939] (B 14105768437 (D L) (D L))))))) (M 2147483647 (M 2496468991 (W 4992937981 [9241] (D (D (W
  39943503841 [157] L)))) (W 4992937981 [9241] (M 9187960021 (W 18375920041 [10939] (D L)) (W 14105768437
  [1319,10939] (B 14105768437 (D L) (M 24595328287 L L)))))) (M 2496468991 (D (D (D L))) (D (M 9187960021 (W
  18375920041 [10939] L) (W 14105768437 [1319,10939] (B 14105768437 L L))))))) (M 2147477503 (M 2147483647 (M
  2496468991 (W 4992937981 [9241,33601] (D (W 19971751921 [61] (W 39943503841 [157] L)))) (W 4992937981
  [9241,33601] (M 9187960021 (W 18375920041 [61,10939] (D L)) (W 14105768437 [1319,10939] (B 14105768437 (W
  28211536873 [61] L) (W 28211536873 [61] L)))))) (M 2496468991 (W 4992937981 [33601] (D (W 19971751921 [61]
  L))) (W 4992937981 [33601] (M 9187960021 (W 18375920041 [61,10939] L) (W 14105768437 [1319,10939] (B
  14105768437 L L)))))) (M 2147483647 (M 2496468991 (W 4992937981 [9241,33601] (D (W 19971751921 [61] L))) (W
  4992937981 [9241,33601] (M 9187960021 (W 18375920041 [61,10939] L) (W 14105768437 [1319,10939] (B 14105768437
  L (W 24595328287 [61] (B 24595328287 L L))))))) (M 2496468991 (W 4992937981 [33601] (D (W 19971751921 [61]
  L))) (W 4992937981 [33601] (M 9187960021 (W 18375920041 [61,10939] L) (W 14105768437 [1319,10939] (B
  14105768437 L L)))))))))))))))))))) (W 19243885 [449,1531] (D (W 54493183 [2383] (B 54493183 (M 67108351 (D (W
  200555743 [829] (B 200555743 (M 384303103 L L) (M 384303103 L L)))) (D (W 200555743 [829] (B 200555743 (M
  384303103 L L) (M 384303103 L L))))) (M 67108351 (M 108973063 (W 200555743 [829] (B 200555743 (M 384303103 L
  L) L)) (W 200555743 [829] (B 200555743 (M 384303103 L L) L))) (M 108973063 (W 200555743 [829] (B 200555743 L
  L)) (W 200555743 [829] (B 200555743 L L))))))))) (M 9621943 (W 19243885 [1531] (D (W 54493183 [2383] (B
  54493183 (M 67108351 (W 134216701 [211,1777] (D L)) (W 134216701 [211,1777] L)) (M 67108351 (W 108973063
  [211,1777] (B 108973063 (D L) (D L))) (W 108973063 [211,1777] (B 108973063 L (D L)))))))) (W 19243885 [1531]
  (D (W 54493183 [2383] (B 54493183 (M 67108351 (W 134216701 [1777] L) (W 134216701 [1777] L)) (M 67108351 (W
  108973063 [1777] (B 108973063 L L)) (W 108973063 [1777] (B 108973063 L L))))))))))))) (W 2405485 [1103] (W
  3405823 [313] (B 3405823 (M 4194271 (M 6267367 (D (W 25069465 [449,1531] (M 33554167 (D L) (D L)))) (D (W
  25069465 [1531] (M 33554167 (D L) L)))) (M 6267367 (D (W 25069465 [449,1531] (D L))) (D (W 25069465 [1531]
  L)))) (M 4194271 (M 6267367 (D (W 25069465 [449,1531] (M 33554167 L L))) (D (W 25069465 [1531] L))) (M 6267367
  (D (W 25069465 [449,1531] L)) (D (W 25069465 [1531] L)))))))) (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B
  3405823 (M 4194271 (M 6267367 (M 9621943 (W 16777183 [449,1531] (B 16777183 (M 33554167 (D L) (D L)) (M
  33554167 (D L) (D L)))) (W 16777183 [449,1531] (B 16777183 (M 33554167 (D L) (D L)) (M 33554167 (D L) (D
  L))))) (M 9621943 (W 16777183 [1531] (B 16777183 (M 33554167 (D L) (D L)) (M 33554167 L L))) (W 16777183
  [1531] (B 16777183 (M 33554167 L L) (M 33554167 L L))))) (M 6267367 (M 9621943 (W 16777183 [449,1531] (B
  16777183 (D L) (D L))) (W 16777183 [449,1531] (B 16777183 (D L) (D L)))) (M 9621943 (W 16777183 [1531] (B
  16777183 (D L) (D L))) (W 16777183 [1531] (B 16777183 (D L) (D L)))))) (M 4194271 (M 6267367 (M 9621943 (W
  16777183 [449,1531] (B 16777183 (M 33554167 L L) (M 33554167 L L))) (W 16777183 [449,1531] (B 16777183 (M
  33554167 L L) (M 33554167 L L)))) (M 9621943 (W 16777183 [1531] (B 16777183 (M 33554167 L L) (M 33554167 L
  L))) (W 16777183 [1531] (B 16777183 (M 33554167 L L) (M 33554167 L L))))) (M 6267367 (M 9621943 (W 16777183
  [449,1531] (B 16777183 (D L) (D L))) (W 16777183 [449,1531] (B 16777183 (D L) (D L)))) (M 9621943 (W 16777183
  [1531] (B 16777183 (D L) L)) (W 16777183 [1531] (B 16777183 L L)))))))) (W 2405485 [1103] (W 3405823 [313] (B
  3405823 (M 4194271 (M 6267367 (D (W 16777183 [449,1531] (B 16777183 L L))) (D L)) (M 6267367 (D L) (D L))) (M
  4194271 (M 6267367 (D L) (D L)) (M 6267367 (D L) (D L))))))))) (M 1048447 (M 1048573 (M 1202743 (W 2096893
  [1103] (B 2096893 (W 3405823 [313,577] (B 3405823 U (M 4194271 U (D (M 9621943 (W 19243885 [113] (D (W
  54493183 [2383] (B 54493183 U (M 67108351 U (W 134216701 [211] (D (M 384303103 (W 768606205 [233] (M 802224127
  (W 1604448253 [8941] (M 1743768583 (M 2147477503 (M 2147483647 (W 4294967293 [21407] (W 8589934585 [9241] (D
  L))) (W 4294967293 [21407] (D L))) (M 2147483647 (W 4294967293 [21407] (W 8589934585 [9241] L)) (W 4294967293
  [21407] (D L)))) (M 2147477503 (M 2147483647 (W 4294967293 [21407] (W 8589934585 [9241] L)) (W 4294967293
  [21407] (D L))) (M 2147483647 (W 4294967293 [21407] (W 8589934585 [9241] L)) (W 4294967293 [21407] (D L))))))
  (W 1604448253 [8941] (M 1743768583 (M 2147477503 (M 2147483647 (W 4294967293 [21407,44699] (W 8589934585
  [9241] L)) (W 4294967293 [21407,44699] (D L))) (M 2147483647 (W 4294967293 [21407,44699] (W 8589934585 [9241]
  L)) (W 4294967293 [21407,44699] L))) (M 2147477503 (M 2147483647 (W 4294967293 [21407,44699] (W 8589934585
  [9241] L)) (W 4294967293 [21407,44699] (D L))) (M 2147483647 (W 4294967293 [21407,44699] (W 8589934585 [9241]
  L)) (W 4294967293 [21407,44699] L))))))) (W 768606205 [233] (M 802224127 (W 1604448253 [8941] (M 1743768583 (M
  2147477503 (M 2147483647 (W 4294967293 [21407] L) (W 4294967293 [21407] L)) (M 2147483647 (W 4294967293
  [21407] L) (W 4294967293 [21407] L))) (M 2147477503 (M 2147483647 (M 2496468991 (W 4992937981 [9241,21407] L)
  (W 4992937981 [9241,21407] L)) (M 2496468991 (W 4992937981 [21407] L) (W 4992937981 [21407] L))) (M 2147483647
  (M 2496468991 (W 4992937981 [9241,21407] L) (W 4992937981 [9241,21407] L)) (M 2496468991 (W 4992937981 [21407]
  L) (W 4992937981 [21407] L)))))) (W 1604448253 [8941] (M 1743768583 (M 2147477503 (M 2147483647 (W 4294967293
  [21407,44699] L) (W 4294967293 [21407,44699] L)) (M 2147483647 (W 4294967293 [21407,44699] L) (W 4294967293
  [21407,44699] L))) (M 2147477503 (M 2147483647 (M 2496468991 (W 4992937981 [9241,21407,44699] L) (W 4992937981
  [9241,21407,44699] L)) (M 2496468991 (W 4992937981 [21407,44699] L) (W 4992937981 [21407,44699] L))) (M
  2147483647 (M 2496468991 (W 4992937981 [9241,21407,44699] L) (W 4992937981 [9241,21407,44699] L)) (M
  2496468991 L (W 4992937981 [21407,44699] L)))))))))))))))) (W 19243885 [113] (D (W 54493183 [2383] (B 54493183
  (M 67108351 (D (W 268433401 [829] L)) (D (W 268433401 [829] L))) (M 67108351 (D (W 268433401 [829] L)) (D (W
  268433401 [829] L)))))))))))) (W 3405823 [313,577] (B 3405823 (M 4194271 (D (M 9621943 U (W 19243885 [113] (M
  33554167 (D (D (W 268433329 [829] (M 384303103 (W 768606205 [233] L) (W 768606205 [233] L))))) (D (D (W
  268433329 [229,829] (M 384303103 L L)))))))) (D (M 9621943 (W 19243885 [113] (D (M 67108351 (W 134216701 [211]
  L) (W 134216701 [211] L)))) (W 19243885 [113] (D (M 67108351 L L)))))) (M 4194271 (D (M 9621943 (W 19243885
  [113] (M 33554167 (W 54493183 [2383] (B 54493183 (W 108986365 [211] L) (W 108986365 [211] L))) (W 54493183
  [2383] (B 54493183 (W 108986365 [211] L) (W 108986365 [211] L))))) (W 19243885 [113] (M 33554167 (W 54493183
  [2383] (B 54493183 (D L) (D L))) (W 54493183 [2383] (B 54493183 L L)))))) (D (M 9621943 (W 19243885 [113] (D
  L)) (W 19243885 [113] (D L))))))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313,577] (B 3405823 (M 4194271 (D
  (W 16777081 [113] (D (M 33554167 (D L) (D L))))) (D (W 16777081 [113] (D L)))) (M 4194271 (D (W 16777081 [113]
  (D L))) (D (W 16777081 [113] (D L)))))) (W 3405823 [313,577] (B 3405823 (M 4194271 (D (W 16777081 [113] (D
  L))) (D (W 16777081 [113] L))) (M 4194271 (D (W 16777081 [113] L)) (D (W 16777081 [113] L)))))))) (M 1202743
  (W 2096893 [1103] (B 2096893 (W 3405823 [313,577] (B 3405823 (M 4194271 (D (M 9621943 (W 16777183 [113] (B
  16777183 (M 33554167 (D L) (D L)) (M 33554167 (D L) (D L)))) (W 16777183 [113] (B 16777183 (M 33554167 (D L)
  (D L)) (M 33554167 (D L) (D L)))))) (D (M 9621943 (W 16777183 [113] (B 16777183 (D L) (D L))) (W 16777183
  [113] (B 16777183 (D L) (D L)))))) (M 4194271 (D (M 9621943 (W 16777183 [113] (B 16777183 (M 33554167 L L) (M
  33554167 L L))) (W 16777183 [113] (B 16777183 (M 33554167 L L) (M 33554167 L L))))) (D (M 9621943 (W 16777183
  [113] (B 16777183 (D L) (D L))) (W 16777183 [113] (B 16777183 (D L) (D L)))))))) (W 3405823 [313,577] (B
  3405823 (M 4194271 (D (M 9621943 (W 16777183 [113] (B 16777183 (M 33554167 L L) (M 33554167 L L))) (W 16777183
  [113] (B 16777183 (M 33554167 L L) (M 33554167 L L))))) (D (M 9621943 (W 16777183 [113] (B 16777183 L L)) (W
  16777183 [113] (B 16777183 L L))))) (M 4194271 (D (M 9621943 (W 16777183 [113] (B 16777183 L L)) (W 16777183
  [113] (B 16777183 L L)))) (D (M 9621943 (W 16777183 [113] (B 16777183 L L)) (W 16777183 [113] (B 16777183 L
  L))))))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313,577] (B 3405823 (M 4194271 (D (W 16777081 [113] L)) (D
  (W 16777081 [113] L))) (M 4194271 (D (W 16777081 [113] L)) (D (W 16777081 [113] L))))) (W 3405823 [313,577] (B
  3405823 (M 4194271 (D (W 16777081 [113] L)) (D (W 16777081 [113] L))) (M 4194271 (D (W 16777081 [113] L)) (D
  L)))))))) (M 1048573 (M 1202743 (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (D (M 9621943 (W
  19243885 [113,1531] (M 33554167 L L)) (W 19243885 [113,1531] L))) (D (M 9621943 (W 19243885 [113,1531] L) (W
  19243885 [113,1531] L)))) (M 4194271 (D (M 9621943 (W 19243885 [113,1531] L) (W 19243885 [113,1531] L))) (D (M
  9621943 (W 19243885 [113,1531] L) (W 19243885 [113,1531] L))))))) (W 2405485 [1103] (W 3405823 [313,577] (B
  3405823 (M 4194271 (D (W 16777081 [113,1531] L)) (D (W 16777081 [113,1531] L))) (M 4194271 (D (W 16777081
  [113,1531] L)) (D L)))))) (M 1202743 (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (D (M
  9621943 (W 16777183 [113,1531] (B 16777183 L L)) L)) (D L)) (M 4194271 (D L) (D L))))) (W 2405485 [1103] (W
  3405823 [313,577] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))))))) (M 783421 (M 1048447 (M
  1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 (M 9621943 (W 19243885
  [449] L) (W 19243885 [449] L)) (M 9621943 (D L) (D L))) (M 6267367 (M 9621943 (W 19243885 [449] L) (W 19243885
  [449] L)) (M 9621943 (D L) (D L)))) (M 4194271 (M 6267367 (M 9621943 (W 19243885 [449] L) (W 19243885 [449]
  L)) (M 9621943 (D L) (D L))) (M 6267367 (M 9621943 (W 19243885 [449] L) (W 19243885 [449] L)) (M 9621943 (D L)
  L))))) (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 (M 9621943 (W 19243885 [449] L) (W 19243885 [449] L))
  (M 9621943 (D L) (D L))) (M 6267367 (M 9621943 (W 19243885 [449] L) L) (M 9621943 L L))) (M 4194271 (M 6267367
  (M 9621943 L L) (M 9621943 L L)) (M 6267367 (M 9621943 L L) (M 9621943 L L))))))) (W 2096893 [1103] (B 2096893
  (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 (D L) (D L)) (M 6267367 (D L) (D L))) (M 4194271 (M 6267367
  (D L) (D L)) (M 6267367 (D L) (D L))))) (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 (D L) (D L)) (M
  6267367 (D L) L)) (M 4194271 (M 6267367 L L) (M 6267367 L L))))))) (M 1202743 (W 2405485 [1103] (W 3405823
  [313] (B 3405823 (M 4194271 (M 6267367 (M 9621943 L L) L) (M 6267367 L L)) (M 4194271 (M 6267367 L L) (M
  6267367 L L))))) (W 2405485 [1103] (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 L L) (M 6267367 L L)) (M
  4194271 (M 6267367 L L) L)))))) (M 1048447 (M 1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313,577] (B
  3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313,577] (B 3405823 (M 4194271 (D L) (D
  L)) (M 4194271 (D L) (D L)))))) (W 2096893 [1103] (B 2096893 (W 3405823 [313,577] (B 3405823 (M 4194271 (D L)
  (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313,577] (B 3405823 (M 4194271 (D L) L) (M 4194271 L L)))))) (M
  1202743 (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 L L) (M 4194271 L L)))) (W 2405485 [1103]
  (W 3405823 [313,577] (B 3405823 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_68 : chk 257 c_68 [391711,150343,131071,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [262111,97927,24481,16381,311,191,137,103,73,47,17,3] 391711 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_69 : T :=
  M 524287 (M 1048447 (M 1048573 (M 1202743 (W 1566847 [1103] (B 1566847 (M 2096893 (W 3405823 [313] (B 3405823
  (M 4194271 (D (M 9621943 (D L) (D L))) (D (M 9621943 (D L) (D L)))) (M 4194271 (D (M 9621943 (D L) (D L))) (D
  (M 9621943 L L))))) (W 3405823 [313] (B 3405823 (M 4194271 (D (M 9621943 (D L) L)) (D L)) (M 4194271 (D L) (D
  L))))) (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D (M 9621943 L L)) (D L)) (M 4194271 (D L) (D L))))
  (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))))) (W 1566847 [1103] (B 1566847
  (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313] (B
  3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))) (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271
  (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D
  L)))))))) (M 1202743 (W 1566847 [1103] (B 1566847 (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D
  L)) (M 4194271 (D L) (D L)))) (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))))
  (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313] (B
  3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))))) (W 1566847 [1103] (B 1566847 (M 2096893 (W
  3405823 [313] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3405823 [313] (B 3405823 (M
  4194271 (D L) (D L)) (M 4194271 (D L) (D L))))) (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 (D L) (D L))
  (M 4194271 (D L) L))) (W 3405823 [313] (B 3405823 (M 4194271 L L) (M 4194271 L L)))))))) (M 1048573 (M 1202743
  (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W
  3133693 [313] (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))))) (W 1566847 [1103] (B 1566847 (W
  3133693 [313] (M 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L)))) (W 3133693 [313] (M 3405823 (M
  4194271 L L) (M 4194271 L L)))))) (M 1202743 (W 1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M
  4194271 (D L) (D L)) (M 4194271 (D L) L))) (W 3133693 [313] (M 3405823 (M 4194271 L L) (M 4194271 L L))))) (W
  1566847 [1103] (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 L L) (M 4194271 L L))) (W 3133693 [313]
  L)))))) (M 1048447 (M 1202743 (W 1566847 [1103] (B 1566847 (M 2096893 (W 3405823 [313] (B 3405823 (M 4194271 L
  L) L)) (W 3405823 [313] (B 3405823 L L))) (M 2096893 (W 3405823 [313] (B 3405823 L L)) (W 3405823 [313] (B
  3405823 L L))))) (W 1566847 [1103] (B 1566847 (M 2096893 (W 3405823 [313] (B 3405823 L L)) (W 3405823 [313] (B
  3405823 L L))) (M 2096893 (W 3405823 [313] (B 3405823 L L)) (W 3405823 [313] (B 3405823 L L)))))) (M 1202743
  (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L))) (W 1566847 [1103] (B 1566847 (W 3133693
  [313] L) (W 3133693 [313] L)))))
set_option maxHeartbeats 20000000 in
theorem hc_69 : chk 257 c_69 [150343,131071,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [391711,262111,97927,24481,16381,311,191,137,103,73,47,17,3] 391711 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_70 : T :=
  M 262111 (M 391711 (M 524221 (M 524287 (M 783421 (M 1048573 (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M
  4194271 (M 6267367 (D (W 25069465 [449,1447] L)) (D L)) (M 6267367 (D L) (D L))) (M 4194271 (M 6267367 (D L)
  (D L)) (M 6267367 (D L) (D L)))))) (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 (D L)
  (D L)) (M 6267367 (D L) (D L))) (M 4194271 (M 6267367 (D L) (D L)) (M 6267367 (D L) L)))))) (M 1048573 (W
  2097145 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))) (W 2097145
  [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))))) (M 783421 (W
  1566841 [1103] (W 3133681 [313] (M 3405823 (M 4194271 L L) L))) (W 1566841 [1103] (W 3133681 [313] L)))) (M
  524287 (M 783421 (M 1048573 (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M 4194271 (M 6267367 L L) (M
  6267367 L L)) (M 4194271 (M 6267367 L L) (M 6267367 L L))))) (W 2097145 [1103] (W 3405823 [313] (B 3405823 (M
  4194271 L L) (M 4194271 L L))))) (M 1048573 (W 2097145 [1103] (W 3405823 [313,577] (B 3405823 (M 4194271 L L)
  (M 4194271 L L)))) (W 2097145 [1103] (W 3405823 [313,577] (B 3405823 L L))))) (M 783421 (W 1566841 [1103] (W
  3133681 [313] L)) (W 1566841 [1103] (W 3133681 [313] L))))) (M 524221 (M 524287 (M 1048573 (W 1566847 [1103]
  (B 1566847 (W 3133693 [313] (M 3405823 (M 4194271 L L) (M 4194271 L L))) (W 3133693 [313] L))) (W 1566847
  [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L)))) (D (W 1566847 [1103] (B 1566847 (W 3133693 [313]
  L) (W 3133693 [313] L))))) (M 524287 (M 1048573 (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693
  [313] L))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L)))) (D (W 1566847 [1103] (B
  1566847 (W 3133693 [313] L) L)))))) (M 391711 (M 524287 (M 783421 (M 1048447 (M 1048573 (W 2096893 [1103] (B
  2096893 (W 3405823 [313] (B 3405823 L L)) (W 3405823 [313] (B 3405823 L L)))) (W 2096893 [1103] (B 2096893 (W
  3405823 [313] (B 3405823 L L)) (W 3405823 [313] (B 3405823 L L))))) (M 1048573 (W 2097145 [1103] (W 3405823
  [313] (B 3405823 L L))) (W 2097145 [1103] L))) (M 1048447 (M 1048573 (W 2096893 [1103] (B 2096893 (W 3405823
  [313,577] (B 3405823 L L)) (W 3405823 [313,577] (B 3405823 L L)))) (W 2096893 [1103] (B 2096893 (W 3405823
  [313,577] (B 3405823 L L)) L))) (M 1048573 (W 2097145 [1103] L) (W 2097145 [1103] L)))) (M 783421 (M 1048447
  (W 2096893 [1103] L) (W 2096893 [1103] L)) (M 1048447 (W 2096893 [1103] L) (W 2096893 [1103] L)))) (M 524287
  (M 1048447 (M 1048573 (W 1566847 [1103] (B 1566847 (M 2096893 L L) (M 2096893 L L))) (W 1566847 [1103] (B
  1566847 (M 2096893 L L) L))) (M 1048573 (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) L)) (W 1566847 [1103]
  (B 1566847 L L)))) (M 1048447 (W 1566847 [1103] (B 1566847 L L)) (W 1566847 [1103] (B 1566847 L L)))))
set_option maxHeartbeats 20000000 in
theorem hc_70 : chk 257 c_70 [131071,18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [150343,97927,24481,16381,311,191,137,103,73,47,17,3] 150343 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_71 : T :=
  M 150343 (M 262111 (M 391711 (M 524221 (M 524287 (M 783421 (M 1048573 (M 1202743 (W 2405485 [1103] (W 3405823
  [313] (B 3405823 (M 6267367 (M 9621943 (W 19243885 [449,1447] L) L) (M 9621943 L L)) (M 6267367 (M 9621943 L
  L) (M 9621943 L L))))) (W 2405485 [1103] (W 3405823 [313] (B 3405823 (M 6267367 (D L) L) (M 6267367 L L)))))
  (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (M 6267367 L L) (M 6267367 L L)))) (W 2405485 [1103]
  (W 3405823 [313] (B 3405823 (M 6267367 L L) (M 6267367 L L)))))) (M 1048573 (M 1202743 (W 2405485 [1103] (W
  3405823 [313,577] (B 3405823 (D L) (D L)))) (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (D L) (D L)))))
  (M 1202743 (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 (D L) (D L)))) (W 2405485 [1103] (W 3405823
  [313,577] (B 3405823 L L)))))) (M 783421 (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 L L))) (W
  2405485 [1103] L)) (M 1202743 (W 2405485 [1103] L) (W 2405485 [1103] L)))) (M 524287 (M 783421 (M 1048573 (M
  1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 (M 6267367 L L) (M 6267367 L L)))) (W 2405485 [1103] (W
  3405823 [313] (B 3405823 (M 6267367 L L) L)))) (M 1202743 (W 2405485 [1103] (W 3405823 [313] (B 3405823 L L)))
  (W 2405485 [1103] (W 3405823 [313] (B 3405823 L L))))) (M 1048573 (M 1202743 (W 2405485 [1103] (W 3405823
  [313,577] (B 3405823 L L))) (W 2405485 [1103] (W 3405823 [313,577] (B 3405823 L L)))) (M 1202743 (W 2405485
  [1103] (W 3405823 [313,577] (B 3405823 L L))) (W 2405485 [1103] L)))) (M 783421 (M 1202743 (W 2405485 [1103]
  L) (W 2405485 [1103] L)) (M 1202743 (W 2405485 [1103] L) (W 2405485 [1103] L))))) (M 524221 (M 524287 (M
  1048573 (M 1202743 (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L))) (W 1566847 [1103] (B
  1566847 (W 3133693 [313] L) (W 3133693 [313] L)))) (M 1202743 (W 1566847 [1103] (B 1566847 (W 3133693 [313] L)
  (W 3133693 [313] L))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L))))) (D (M 1202743
  (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L))) (W 1566847 [1103] (B 1566847 L L)))))
  (M 524287 (M 1048573 (M 1202743 (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L))) (W
  1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313] L)))) (M 1202743 (W 1566847 [1103] (B 1566847
  (W 3133693 [313] L) (W 3133693 [313] L))) (W 1566847 [1103] (B 1566847 (W 3133693 [313] L) (W 3133693 [313]
  L))))) (D (M 1202743 (W 1566847 [1103] (B 1566847 L L)) (W 1566847 [1103] (B 1566847 L L))))))) (M 391711 (M
  524287 (M 783421 (M 1048447 (M 1048573 (M 1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 L
  L)) (W 3405823 [313] (B 3405823 L L)))) (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 L L)) L))) (M
  1202743 (W 2096893 [1103] (B 2096893 (W 3405823 [313] (B 3405823 L L)) L)) (W 2096893 [1103] (B 2096893 L
  L)))) (M 1048573 (M 1202743 (W 2405485 [1103] L) (W 2405485 [1103] L)) (M 1202743 (W 2405485 [1103] L) (W
  2405485 [1103] L)))) (M 1048447 (M 1048573 (M 1202743 (W 2096893 [1103] (B 2096893 L L)) (W 2096893 [1103] (B
  2096893 L L))) (M 1202743 (W 2096893 [1103] (B 2096893 L L)) (W 2096893 [1103] (B 2096893 L L)))) (M 1048573
  (M 1202743 (W 2405485 [1103] L) (W 2405485 [1103] L)) (M 1202743 (W 2405485 [1103] L) (W 2405485 [1103] L)))))
  (M 783421 (M 1048447 (M 1202743 (W 2096893 [1103] (B 2096893 L L)) (W 2096893 [1103] (B 2096893 L L))) (M
  1202743 (W 2405485 [1103] L) (W 2405485 [1103] L))) (M 1048447 (M 1202743 (W 2096893 [1103] (B 2096893 L L))
  L) (M 1202743 L L)))) (M 524287 (M 1048447 (M 1048573 (M 1202743 (W 1566847 [1103] (B 1566847 (M 2096893 L L)
  L)) (W 1566847 [1103] (B 1566847 L L))) (M 1202743 (W 1566847 [1103] (B 1566847 L L)) (W 1566847 [1103] (B
  1566847 L L)))) (M 1048573 (M 1202743 (W 1566847 [1103] (B 1566847 L L)) (W 1566847 [1103] (B 1566847 L L)))
  (M 1202743 (W 1566847 [1103] (B 1566847 L L)) L))) (M 1048447 L L)))) (M 262111 (M 391711 (M 524221 (M 524287
  (M 783421 (M 1048573 (W 2097145 [1103] L) (W 2097145 [1103] L)) (M 1048573 (W 2097145 [1103] L) (W 2097145
  [1103] L))) (M 783421 (W 1566841 [1103] L) (W 1566841 [1103] L))) (M 524287 (M 783421 (M 1048573 (W 2097145
  [1103] L) (W 2097145 [1103] L)) (M 1048573 (W 2097145 [1103] L) (W 2097145 [1103] L))) (M 783421 (W 1566841
  [1103] L) (W 1566841 [1103] L)))) (M 524221 (M 524287 (M 1048573 (W 1566847 [1103] (B 1566847 L L)) (W 1566847
  [1103] (B 1566847 L L))) (D L)) (M 524287 (D L) (D L)))) (M 391711 (M 524287 (M 783421 (M 1048447 L L) (M
  1048447 L L)) (M 783421 L L)) (M 524287 (M 1048447 L L) (M 1048447 L L))))
set_option maxHeartbeats 20000000 in
theorem hc_71 : chk 257 c_71 [18793,12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [131071,97927,24481,16381,311,191,137,103,73,47,17,3] 131071 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_72 : T :=
  M 24481 (D (D (M 131071 (W 262111 [151] (B 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (D
  (M 524287 (M 1048447 L L) (M 1048447 L L))))) (W 262111 [151] (B 262111 (D L) (D L)))))) (D (D (M 97927 (M
  131071 (M 262111 (D L) (D L)) (M 262111 L L)) (M 131071 (M 262111 L L) (M 262111 L L)))))
set_option maxHeartbeats 20000000 in
theorem hc_72 : chk 257 c_72 [12241,9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [18793,16381,311,191,137,103,73,47,17,3] 18793 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_73 : T :=
  M 16381 (M 18793 (W 37585 [181] (D (M 131071 (M 150343 (D (M 524287 (M 783487 L L) (M 783487 L L))) (D (M
  524287 (M 783487 L L) L))) (M 150343 (D (M 524287 L L)) (D (M 524287 L L)))))) (W 37585 [181] (D (M 131071 (D
  L) (D L))))) (M 18793 (D (D (M 131071 (M 150343 (M 262111 L L) (M 262111 L L)) (M 150343 L L)))) (D (D (M
  131071 L L))))
set_option maxHeartbeats 20000000 in
theorem hc_73 : chk 257 c_73 [9397,8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [12241,311,191,137,103,73,47,17,3] 12241 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_74 : T :=
  M 12241 (M 16381 (M 24481 (W 37591 [181] (B 37591 (M 75181 (M 131071 (W 262141 [151] (D L)) (W 262141 [151] (D
  L))) (M 131071 (W 262141 [151] (D L)) (W 262141 [151] (D L)))) (D (W 131071 [109] (B 131071 (W 216967 [151] (B
  216967 (D L) (D L))) (W 216967 [151] (B 216967 L L))))))) (W 37591 [181] (B 37591 (M 75181 (M 97927 (M 131071
  (D L) (D L)) (M 131071 (D L) (D L))) (M 97927 (M 131071 (D L) (D L)) (M 131071 (D L) (D L)))) (D (M 97927 (W
  131071 [109] (B 131071 (M 216967 L L) (M 216967 L L))) (W 131071 [109] (B 131071 (M 216967 L L) (M 216967 L
  L)))))))) (M 24481 (M 37591 (M 75181 (M 131071 (W 262111 [151] (B 262111 L L)) (W 262111 [151] (B 262111 L
  L))) (M 131071 (W 262111 [151] (B 262111 L L)) L)) (D (W 131071 [109] (B 131071 (W 216967 [151] (B 216967 L
  L)) L)))) (M 37591 (M 75181 (M 97927 (M 131071 L L) (M 131071 L L)) (M 97927 L L)) (D (M 97927 L L))))) (M
  16381 (D (W 37591 [181] (B 37591 (M 75181 (M 131071 L L) (M 131071 L L)) (D (W 131071 [109] (B 131071 L
  L)))))) (D (M 37591 (D L) (D L))))
set_option maxHeartbeats 20000000 in
theorem hc_74 : chk 257 c_74 [8191,6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [9397,311,191,137,103,73,47,17,3] 9397 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_75 : T :=
  M 9397 (M 12241 (M 18793 (M 24481 (D (D (M 131071 (M 150343 (W 300685 [151] L) L) L))) (D (D L))) (M 24481 (D
  (D L)) (D (D L)))) (M 18793 (D (D L)) (D (D L)))) (M 12241 (M 24481 (M 37591 (D L) (D L)) (M 37591 (D L) (D
  L))) (D (M 37591 L L)))
set_option maxHeartbeats 20000000 in
theorem hc_75 : chk 257 c_75 [6121,3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [8191,311,191,137,103,73,47,17,3] 8191 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_76 : T :=
  M 8191 (M 9397 (M 16381 (M 18793 (W 37585 [181] (D L)) (W 37585 [181] (D L))) (M 18793 (D (D L)) (D (D L))))
  (M 16381 (D (W 37591 [181] (B 37591 (D L) (D L)))) (D (M 37591 L L)))) (M 9397 (M 18793 (D L) (D L)) (D (D
  L)))
set_option maxHeartbeats 20000000 in
theorem hc_76 : chk 257 c_76 [3061,1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [6121,311,191,137,103,73,47,17,3] 6121 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_77 : T :=
  D (M 8191 (M 9397 (M 16381 (M 18793 (W 37585 [181] L) (W 37585 [181] L)) (M 18793 (D L) (D L))) (M 16381 (D L)
  (D L))) (M 9397 (D L) (D L)))
set_option maxHeartbeats 20000000 in
theorem hc_77 : chk 257 c_77 [1663,1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [3061,311,191,137,103,73,47,17,3] 3061 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_78 : T :=
  M 3061 (M 3301 (M 6121 (M 8191 (M 12241 (M 16381 (M 24481 (M 26407 (W 52813 [181] L) (W 52813 [181] L)) (M
  26407 (W 52813 [181] L) (W 52813 [181] L))) (M 24481 (M 26407 (D L) (D L)) (M 26407 (D L) (D L)))) (M 16381 (M
  26407 (W 52813 [181] L) (W 52813 [181] L)) (M 26407 (D L) L))) (M 12241 (D L) (D L))) (M 8191 (M 16381 (M
  26407 L L) (M 26407 L L)) (D L))) (M 3847 (M 6121 (M 8191 (M 12241 (M 16381 (M 24481 (W 48961 [181] L) (W
  48961 [181] L)) (M 24481 (D L) (D L))) (M 16381 (D L) (D L))) (M 12241 (D L) (D L))) (M 8191 (M 16381 (D L) (D
  L)) (D L))) (M 6121 (M 8191 (M 9397 (M 12241 (M 16381 (M 18793 (M 24481 (W 48961 [181] L) (W 48961 [181] L))
  (M 24481 L L)) (M 18793 (M 24481 L L) (M 24481 L L))) (M 16381 (M 18793 (W 37585 [181] L) (W 37585 [181] L))
  (M 18793 (D L) L))) (M 12241 (M 15391 (M 16381 (M 24481 L L) (M 24481 L L)) (M 16381 (M 24481 L L) (M 24481 L
  L))) (M 15391 (M 16381 (M 30781 L L) (M 30781 L L)) (M 16381 (D L) (D L))))) (M 9397 (M 12241 (M 18793 L L) (M
  18793 L L)) (M 12241 (M 15391 L (M 24481 L L)) (M 15391 L L)))) (M 8191 (M 9397 (M 16381 L L) (M 15391 L (M
  16381 (D L) L))) (M 9397 (D L) (M 15391 L L)))))) (M 3301 (D (M 8191 (D L) (D L))) (M 3847 (D (M 8191 (D L) (D
  L))) (D (M 8191 (M 9397 (M 16381 L L) (M 15391 L L)) (M 9397 L (M 15391 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_78 : chk 257 c_78 [1531,733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [1663,311,191,137,103,73,47,17,3] 1663 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_79 : T :=
  M 1663 (D (D (M 8191 (M 9397 (M 16381 L L) (M 16381 L L)) (M 9397 L L)))) (M 3301 (D L) (M 3847 (D L) (D L)))
set_option maxHeartbeats 20000000 in
theorem hc_79 : chk 257 c_79 [733,383,367,127,37,23,19,13,7,5,11,31,43,61,257] [1531,311,191,137,103,73,47,17,3] 1531 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_80 : T :=
  D (M 1531 (M 1663 (M 3061 (M 6121 (M 8191 (M 9397 L (M 11743 L L)) L) (M 8191 (M 9397 L L) L)) (D (M 8191 L
  L))) (M 3061 (M 3301 (M 6121 L L) (M 3847 (M 6121 L L) (M 6121 L L))) (M 3301 (D L) (M 3847 (D L) (D L))))) (M
  1663 (D (D L)) (M 3301 (D L) (M 3847 L (D L)))))
set_option maxHeartbeats 20000000 in
theorem hc_80 : chk 257 c_80 [383,367,127,37,23,19,13,7,5,11,31,43,61,257] [733,311,191,137,103,73,47,17,3] 733 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_81 : T :=
  M 443 (M 733 (D (M 1663 (D (D L)) (M 3301 (D L) (D L)))) (D (M 1663 (D (D L)) (M 3301 L L)))) (M 733 (M 761 (D
  (M 1663 (D (D L)) (D (M 3847 L L)))) (M 887 (M 1663 (D (M 3547 (D L) (D L))) (M 3301 L (M 3547 (D L) L))) (M
  1523 (M 1663 (D (M 6091 L L)) (D L)) (M 1663 (D (M 4397 L L)) (M 3301 L L))))) (M 761 (D (M 1663 (D L) (D L)))
  (M 887 (M 1663 (D L) (M 3301 L L)) (M 1523 (M 1663 (D L) (D L)) (M 1663 (D L) (M 3301 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_81 : chk 257 c_81 [367,127,37,23,19,13,7,5,11,31,43,61,257] [383,311,191,137,103,73,47,17,3] 383 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_82 : T :=
  M 383 (D (M 1471 (M 1531 (M 1663 (M 3061 (D L) (D L)) (M 3061 (M 3301 L L) L)) (M 1663 (D L) (M 3301 L L))) (M
  1531 (M 1663 (M 3061 L L) (M 3061 L L)) (M 1663 (D L) (M 3301 L L))))) (M 443 (D (M 1471 (M 1663 (D L) (M 3301
  L L)) (M 1663 (D L) (M 3301 L L)))) (M 761 (M 1471 (M 1663 (D L) (D L)) (M 1663 (D L) L)) (M 887 (M 1471 (M
  1663 (D L) (M 3301 L L)) (M 1663 (D L) L)) (M 1103 (M 1663 L L) (M 1471 (M 1523 (M 1663 (D L) L) (M 1663 (D L)
  (M 3301 L L))) (M 1523 L (M 1663 (M 2207 L L) L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_82 : chk 257 c_82 [127,37,23,19,13,7,5,11,31,43,61,257] [367,311,191,137,103,73,47,17,3] 367 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_83 : T :=
  M 137 (D (D (M 547 (M 1093 (M 1663 L L) (M 1663 L L)) (D L)))) (M 191 (M 367 (M 733 (D (M 1663 (D L) L)) (D
  L)) (D (D L))) (M 311 (M 367 (M 733 (D L) (D L)) (D (D L))) (M 367 (M 383 (M 733 (D L) (D L)) (M 443 (M 733 (D
  L) (D L)) (M 733 (M 887 L (M 1663 L L)) (M 887 L L)))) (M 383 (D (M 1471 L L)) (M 443 (D L) (D L))))))
set_option maxHeartbeats 20000000 in
theorem hc_83 : chk 257 c_83 [37,23,19,13,7,5,11,31,43,61,257] [127,103,73,47,17,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_84 : T :=
  U
set_option maxHeartbeats 20000000 in
theorem hc_84 : chk 257 c_84 [151,127,103,47,23,19,13,7,5,11,31,43,61,257] [37,17,3] 151 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_85 : T :=
  M 607 (M 733 U (M 751 U (M 823 U (M 1213 U (D (D (M 8191 (M 11743 (M 13183 (M 16381 (M 19423 (W 38845 [181] (D
  (W 131071 [263] (B 131071 (M 155383 U (D (M 524287 (M 770047 (M 1048573 U (W 2097145 [233,271] (M 3348481 (M
  4194271 (D (D (M 16777183 (M 33548287 (M 33554167 (W 67108333 [397,2693] (D L)) (W 67108333 [397,2693] (D L)))
  (M 33554167 (W 67108333 [2693] (W 134216665 [1381] L)) (W 67108333 [2693] (W 134216665 [1381] L)))) (M
  33548287 (M 33554167 (W 67108333 [397,2693] (D L)) (W 67108333 [397,2693] (D L))) (M 33554167 (W 67108333
  [2693] (W 134216665 [1381] L)) (W 67108333 [2693] L)))))) (D (D (M 16777183 (M 33548287 (W 67096573 [2693] L)
  (W 67096573 [2693] L)) (M 33548287 (W 67096573 [2693] L) (W 67096573 [2693] L)))))) (W 4194271 [113] (B
  4194271 (W 8388541 [173] (W 13393927 [179] (B 13393927 (M 16777183 (M 33548287 (M 33554167 (W 67108333
  [397,2693] L) (W 67108333 [397,2693] L)) (M 33554167 (W 67108333 [2693] L) (W 67108333 [2693] L))) (M 33548287
  (M 33554167 (W 67108333 [397,2693] L) (W 67108333 [397,2693] L)) (M 33554167 (W 67108333 [2693] L) (W 67108333
  [2693] L)))) (W 16777183 [113] (B 16777183 (W 33548287 [3803] (B 33548287 (M 33554167 (W 67108333 [397,2693]
  L) (W 67108333 [397,2693] L)) (M 33554167 (W 66572383 [2693] (B 66572383 L L)) (W 66572383 [2693] (B 66572383
  L L))))) (W 33548287 [3803] (B 33548287 (M 33554167 (W 67108333 [397,2693] L) (W 67108333 [397,2693] L)) (M
  33554167 (W 66572383 [2693] (B 66572383 L L)) (W 66572383 [2693] (B 66572383 L L)))))))))) (W 8388541 [173] (W
  13393927 [179] (B 13393927 (M 16777183 (M 33548287 L L) (M 33548287 L L)) (W 16777183 [113] (B 16777183 (W
  33292033 [3803] (B 33292033 L L)) (W 33292033 [3803] (B 33292033 L L)))))))))))) (M 1048573 (W 2097145 [233]
  (M 2478403 (W 4194271 [113] (B 4194271 (W 8388541 [173] (W 16777081 [113,179] (W 33548287 [3803] (B 33548287
  (M 33554167 (W 67108333 [397,2693] L) (W 67108333 [397,2693] L)) (M 33554167 (W 66572383 [2693] (B 66572383 L
  L)) (W 66572383 [2693] (B 66572383 L L))))))) (W 8388541 [173] (W 16777081 [113,179] (W 33292033 [3803] (B
  33292033 L L)))))) (M 3079627 (M 3348481 (M 4194271 (D (D (D (M 33554167 (W 67108333 [2693] L) (W 67108333
  [2693] L))))) (D (D (D L)))) (M 4194271 (W 8388541 [173] (W 13393927 [179] (B 13393927 (D (M 33554167 L L)) (W
  26787853 [113,3803] (M 33554167 L L))))) (W 8388541 [173] (W 13393927 [179] (B 13393927 (D L) (W 26787853
  [113,3803] L)))))) (M 3348481 (W 4194271 [317] (B 4194271 (D (D (M 33548287 L L))) (D (D (M 33548287 L L)))))
  (W 4194271 [113,317] (B 4194271 (W 8388541 [173] (W 13393927 [179] (B 13393927 (D L) (W 26787853 [113,3803]
  L)))) (W 8388541 [173] (W 13393927 [179] (B 13393927 (D L) (W 26787853 [113,3803] L)))))))))) (W 2097145 [233]
  (M 2478403 (W 4194271 [113] (B 4194271 (W 8388541 [173] (W 16777081 [113,179] L)) (W 8388541 [173] (W 16777081
  [113,179] L)))) (M 3079627 (M 3348481 (M 4194271 (D (D L)) (D (D L))) (M 4194271 (W 8388541 [173] (W 13393927
  [179] (B 13393927 L L))) (W 8388541 [173] (W 13393927 [179] (B 13393927 L L))))) (M 3348481 (W 4194271 [317]
  (B 4194271 (D (D L)) (D (D L)))) (W 4194271 [113,317] (B 4194271 (W 8388541 [173] (W 13393927 [179] (B
  13393927 L L))) (W 8388541 [173] (W 13393927 [179] (B 13393927 L L))))))))))) (M 770047 (D (W 3080185
  [233,271] (M 3348481 (M 4194271 (D L) (D L)) (W 4194271 [113] (B 4194271 (W 8388541 [173] L) (W 8388541 [173]
  L)))))) (D (W 2478403 [233] (B 2478403 (W 4194271 [113] (B 4194271 (W 8388541 [173] L) (W 8388541 [173] L)))
  (M 3079627 (M 3348481 (M 4194271 (D L) L) (M 4194271 (W 8388541 [173] L) (W 8388541 [173] L))) (M 3348481 (W
  4194271 [317] (B 4194271 (D L) (D L))) (W 4194271 [113,317] (B 4194271 (W 8388541 [173] L) (W 8388541 [173]
  L)))))))))))) (M 155383 (D (M 524287 (M 770047 (M 1048573 (W 2097145 [233,271] (M 3348481 (D (D (D L))) (W
  6696961 [113] (W 13393921 [179] (M 13393927 (D L) (W 26787853 [113] L)))))) (W 2097145 [233,271] (M 3348481 (D
  (D L)) (W 6696961 [113] (W 13393921 [179] L))))) (M 1048573 (W 2097145 [233] (M 2478403 (W 4956805 [113] (D
  L)) (M 3079627 (M 3348481 (D (D L)) (D (W 13393921 [179] L))) (M 3348481 (D (D L)) (W 6696961 [113] (W
  13393921 [179] L)))))) (W 2097145 [233] (M 2478403 (W 4956805 [113] (D L)) (M 3079627 (M 3348481 (D L) (D L))
  (M 3348481 (D L) (W 6696961 [113] L))))))) (M 770047 (D (W 3080185 [233,271] (M 3348481 (D L) (W 6696961 [113]
  L)))) (D (W 2478403 [233] (B 2478403 (W 4956805 [113] L) (M 3079627 L L))))))) (D (M 524287 (M 770047 (M
  1048573 (W 2097145 [233,271] (M 3348481 L L)) (W 2097145 [233,271] (M 3348481 L L))) (M 1048573 (W 2097145
  [233] L) (W 2097145 [233] L))) (M 770047 (D (W 3080185 [233,271] L)) (D L))))))))) (W 38845 [181] (D (W 131071
  [263] (B 131071 (D (D L)) (D L)))))) (M 19423 (D (D (W 131071 [263] (B 131071 (M 155383 (M 262111 (D L) (D L))
  (M 262111 (D L) (D L))) (M 155383 (M 262111 L L) (M 262111 L L)))))) (D (D (W 131071 [263] (B 131071 (M 262111
  L L) L)))))) (M 16381 (M 19423 (M 26161 (W 52321 [181] (B 52321 (D (W 131071 [269] (B 131071 (M 155383 (D (M
  524287 (M 770047 (M 1048573 (W 1674271 [271] (B 1674271 L L)) (W 1674271 [271] (B 1674271 L L))) (M 1048573 (M
  1674271 L L) (M 1674271 L L))) (M 770047 (D L) (D L)))) (D (M 524287 (M 770047 (M 1048573 L L) (M 1048573 L
  L)) (M 770047 L L)))) (M 155383 (D (M 524287 (M 770047 (M 1048573 L L) L) (M 770047 L L))) (D (M 524287 (M
  770047 L L) L)))))) (D (M 131071 (M 155383 (D (M 524287 (M 770047 L L) L)) (D (M 524287 L L))) (M 155383 (D (M
  524287 L L)) (D L)))))) (W 52321 [181] (D (W 131071 [227] (B 131071 (M 155383 (M 210943 (D L) (M 309823 L L))
  (M 210943 (D L) (M 309823 L L))) (M 155383 (M 210943 L L) (M 210943 L L))))))) (M 26161 (W 52321 [181] (B
  52321 (D (W 131071 [269] (B 131071 (D L) (D L)))) (D (M 131071 (D L) (D L))))) (W 52321 [181] (D (W 131071
  [227] (B 131071 (M 210943 L L) L)))))) (M 19423 (M 26161 (M 52321 (D (W 131071 [269] (B 131071 (M 155383 (M
  262111 L L) (M 262111 L L)) (M 155383 (M 262111 L L) L)))) (D (M 131071 (M 155383 (M 262111 L L) (M 262111 L
  L)) L))) (D (D (W 131071 [227] (B 131071 L L))))) (M 26161 (M 52321 (D L) (D L)) (D (D L)))))) (M 13183 (M
  16381 (M 19423 (W 38845 [181] (D (W 131071 [263] (B 131071 (M 155383 (D L) (D L)) (M 155383 (D L) (D L))))))
  (W 38845 [181] (D (W 131071 [263] (B 131071 L L))))) (M 19423 (D (D (W 131071 [263] (B 131071 L L)))) (D (D
  L)))) (M 16381 (M 19423 (M 26161 (W 52321 [181] (B 52321 (D (W 131071 [269] (B 131071 (M 155383 (D L) L) L)))
  (D L))) (W 52321 [181] (D L))) (M 26161 (W 52321 [181] (B 52321 (D L) (D L))) (W 52321 [181] (D L)))) (M 19423
  (M 26161 (M 52321 (D L) (D L)) (D (D L))) (M 26161 (M 52321 (D L) (D L)) (D (D L))))))) (M 11743 (M 13183 (M
  19423 (D (D L)) (D (D L))) (M 19423 (M 26161 (D L) (D L)) (M 26161 (D L) (D L)))) (M 13183 (M 19423 (D (D L))
  (D (D L))) (M 19423 (M 26161 (D L) (D L)) (M 26161 (D L) (D L)))))))))))) (M 733 (M 751 U (M 823 U (D (D (M
  3571 (D (M 8191 (M 13183 (M 16381 (D (W 65521 [181] (W 131041 [229,263] L))) (D (D (W 131041 [229,263] L))))
  (M 16381 (M 26161 (W 52321 [181] (B 52321 (D L) (D L))) (W 52321 [181] (D L))) (M 26161 (D L) (D L)))) (M
  13183 (D (D L)) (M 26161 (D L) (D L))))) (D (M 8191 (M 13183 (M 16381 (D (W 65521 [167,181] L)) (D L)) (M
  16381 (M 26161 (W 52321 [167,181] L) (W 52321 [167,181] L)) (M 26161 (W 52321 [167] L) (W 52321 [167] L)))) (M
  13183 (D L) (M 26161 L L))))))))) (M 751 (M 823 U (D (D (M 6007 (M 8191 (M 11743 (M 13183 (M 16381 (D (W 65521
  [167,181] (W 131041 [263] L))) (D (W 65521 [167] L))) (M 16381 (M 26161 (W 52321 [167,181] (B 52321 (D L) (D
  L))) (W 52321 [167,181] (D L))) (M 26161 (W 52321 [167] L) (W 52321 [167] L)))) (M 13183 (M 16381 (D (W 65521
  [167,181] L)) (D (W 65521 [167] L))) (M 16381 (M 26161 (W 52321 [167,181] L) (W 52321 [167,181] L)) (M 26161
  (W 52321 [167] L) (W 52321 [167] L))))) (M 11743 (M 13183 (D (W 52729 [167] L)) (M 26161 (W 52321 [167] L) (W
  52321 [167] L))) (M 13183 (D (W 52729 [167] L)) (M 26161 L L)))) (M 8191 (M 11743 (M 13183 (M 16381 (M 28537
  (W 57073 [181] L) (W 57073 [167,181] L)) (M 28537 (D L) (W 57073 [167] L))) (M 16381 (M 26161 (M 28537 (W
  52321 [181] (B 52321 L L)) (W 52321 [167,181] (B 52321 L L))) (M 28537 (W 57073 [181] L) (W 57073 [167,181]
  L))) (M 26161 (M 28537 L (W 52321 [167] (B 52321 L L))) (M 28537 (D L) (W 57073 [167] L))))) (M 13183 (M 16381
  (M 28537 (W 57073 [181] L) (W 57073 [167,181] L)) (M 28537 (D L) (W 57073 [167] L))) (M 16381 (M 26161 (M
  28537 L L) (M 28537 L (W 57073 [167,181] L))) (M 26161 L (M 28537 L L))))) (M 11743 (M 13183 (D L) (M 26161 L
  L)) (M 13183 (D L) (M 26161 L L)))))))) (M 823 (D (D (M 3571 (D (M 8191 (M 11743 (M 16381 (D (W 65521 [181]
  L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D L))) (M 11743 (D (D L)) (D L)))) (D (M 8191 (M 11743 (M 16381
  (D L) (D L)) (M 16381 (D L) (D L))) (M 11743 (D L) (D L))))))) (D (D (M 3571 (D L) (D L)))))))
set_option maxHeartbeats 20000000 in
theorem hc_85 : chk 257 c_85 [367,127,103,47,23,19,13,7,5,11,31,43,61,257] [151,37,17,3] 367 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_86 : T :=
  M 607 (M 751 (M 823 (M 1213 U (M 1471 U (D (D (M 6007 (M 8191 (M 16381 (M 19423 (W 38845 [181] (D (M 94207 L
  L))) (W 38845 [181] (M 55843 (D L) (M 94207 L L)))) (M 19423 (D (D L)) (D (M 55843 L L)))) (D (M 19423 (D L)
  (D L)))) (M 8191 (M 16381 (M 19423 (W 38845 [181] (D L)) (W 38845 [181] (M 55843 L L))) (M 19423 (D (D L)) (D
  L))) (D (M 19423 (D L) (D L))))))))) (M 1213 (M 1471 (D (D (M 6007 (M 8191 (M 13183 U (M 16381 U (M 26161 U (W
  52321 [103] (D (W 131071 [227] (B 131071 U (W 210943 [139] (B 210943 (M 262111 U (M 308101 U (M 524287 U (M
  1048447 U (D (D (M 5978143 (D (W 23912569 [1531] L)) (D (M 12050431 (W 24100861 [113,1531,2971] L) (W 24097921
  [113,199,1531,2971] (B 24097921 L L))))))))))) (M 262111 (M 308101 U (M 524221 U (M 524287 U (D (M 1212103 (D
  (D (W 9696817 [137] (W 19393633 [113] L)))) (M 1237441 (M 2474881 (D (M 5978143 (W 11956285 [137] (W 23912569
  [181] (W 47825137 [761] L))) (W 11956285 [137] (M 12050431 (W 24100861 [113,181,2971] (B 24100861 (W 48201721
  [761] L) (W 48201721 [761] L))) (W 24100861 [113,181,2971] (W 48201721 [761] L)))))) (D (M 5978143 (W 11956285
  [137] (D L)) (W 11956285 [137] (M 12050431 (W 24100861 [113,2971] L) (W 24100861 [113,2971] L)))))) (W 2474881
  [547] (W 4949761 [233] (W 5978143 [457] (B 5978143 (W 11956285 [137] L) (W 11956285 [137] L))))))))))) (M
  308101 (M 524287 (W 1048447 [101] (B 1048447 U (M 1048573 U (M 1212103 U (M 1237441 U (W 2474881 [239] (D (W
  6749383 [457] (B 6749383 (M 9859231 (M 12050431 (M 16777183 U (M 24100861 U (D (M 49209343 (M 53995063 U (D (D
  (M 315495391 (W 630990781 [233] (D (M 2147483647 (D L) (D L)))) (W 630990781 [233] (D (M 2147483647 L L)))))))
  (M 53995063 (D (D (M 315495391 (W 630990781 [233] (D (M 2147483647 L L))) (W 630990781 [233] (D L))))) (D (D
  (M 315495391 (W 630990781 [233] L) (W 630990781 [233] L))))))))) (M 16777183 (W 33554365 [199] (M 49209343 (M
  53995063 (D (D (M 315495391 (W 630990781 [233] (W 1261981561 [109] L)) (W 630990781 [233] (W 1261981561 [109]
  L))))) (D (D (M 315495391 (W 630990781 [233] L) (W 630990781 [233] L))))) (M 53995063 (D (D (W 315495391
  [10141] (B 315495391 (W 630990781 [233] L) (W 630990781 [233] L))))) (D (D (W 315495391 [10141] (B 315495391 L
  L))))))) (W 33554365 [199] (M 49209343 (M 53995063 (D (D L)) (D (D L))) (M 53995063 (D (D L)) (D (D L)))))))
  (M 12050431 (M 16777183 (M 24100861 (D (M 49209343 (M 53995063 U (D (D (D (W 863920993 [191,233,21841] (D
  L)))))) (M 53995063 (D (D (D (W 863920993 [191,233,21841] (D L))))) (D (D (D (W 863920993 [191,233,21841]
  L))))))) (D (M 49209343 (M 53995063 (D (D (D L))) (D (D (D L)))) (M 53995063 (D (D (D L))) (D (D L)))))) (M
  24100861 (D (M 49209343 (M 53995063 (D (D (D L))) (D (D L))) (M 53995063 (D (D L)) (D (D L))))) (D (M 49209343
  (M 53995063 (D (D L)) (D (D L))) (M 53995063 (D (D L)) (D L)))))) (M 16777183 (W 33554365 [199] (M 49209343 (M
  53995063 (D (D L)) (D L)) (M 53995063 (D L) (D L)))) (W 33554365 [199] (M 49209343 (M 53995063 (D L) (D L)) (M
  53995063 (D L) (D L))))))) (M 9859231 (M 12050431 (W 16777183 [1531] (B 16777183 (M 19799071 (M 24100861 (D (D
  (D (M 315495391 (W 630990781 [233] L) (W 630990781 [233] L))))) (D (D (D (M 315495391 L L))))) (M 24100861 (D
  (M 49209343 (M 54001663 (D (D (M 315495391 (W 630990781 [233] L) (W 630990781 [233] L)))) (D (D (M 315495391 L
  L)))) (M 54001663 (D (D (M 315495391 L L))) (W 108003325 [1913] (D L))))) (D (M 49209343 (M 54001663 (D (D L))
  (D (D L))) (M 54001663 (D (D L)) (W 108003325 [1913] (D L))))))) (M 19799071 (M 24100861 (D (D (D L))) (D (D
  (D L)))) (M 24100861 (D (M 49209343 (M 54001663 (D (D L)) (M 108003121 (D L) (D L))) (M 54001663 (D (D L)) (W
  108003121 [1913] (B 108003121 (D L) (D L)))))) (D (M 49209343 (M 54001663 (D (D L)) (M 108003121 L L)) (M
  54001663 (D L) (W 108003121 [1913] (B 108003121 L L))))))))) (W 16777183 [1531] (B 16777183 (W 19799071 [199]
  (B 19799071 (M 24097921 (D (D (D L))) (D (D L))) (M 24097921 (D (M 49209343 (M 54001663 (D (D L)) (D L)) (M
  54001663 (D L) (W 108003325 [1913] L)))) (D (M 49209343 (M 54001663 (D L) (D L)) (M 54001663 (D L) (W
  108003325 [1913] L))))))) (W 19799071 [199] (B 19799071 (M 24097921 (D (D L)) (D (D L))) (M 24097921 (D (M
  49209343 (M 54001663 (D L) (M 108003121 L L)) (M 54001663 (D L) (W 108003121 [1913] (B 108003121 L L))))) (D
  (M 49209343 (M 54001663 (D L) (M 108003121 L L)) (M 54001663 (D L) (W 108003121 [1913] (B 108003121 L
  L))))))))))) (M 12050431 (W 16777183 [1531] (B 16777183 (M 19799071 (M 24100861 (D (D (D L))) (D (D L))) (M
  24100861 (D (M 49209343 (M 54001663 (D (D L)) (D L)) (M 54001663 (D L) (W 108003325 [1913] L)))) (D (M
  49209343 (M 54001663 (D L) (D L)) (M 54001663 (D L) (W 108003325 [1913] L)))))) (M 19799071 (M 24100861 (D (D
  L)) (D (D L))) (M 24100861 (D (M 49209343 (M 54001663 (D L) (M 108003121 L L)) (M 54001663 (D L) (W 108003121
  [1913] (B 108003121 L L))))) (D (M 49209343 (M 54001663 (D L) (M 108003121 L L)) (M 54001663 (D L) (W
  108003121 [1913] (B 108003121 L L))))))))) (W 16777183 [1531] (B 16777183 (W 19799071 [199] (B 19799071 (M
  24097921 (D (D L)) (D (D L))) (M 24097921 (D (M 49209343 (M 54001663 (D L) (D L)) (M 54001663 (D L) L))) (D (M
  49209343 (M 54001663 (D L) (D L)) (M 54001663 (D L) L)))))) (W 19799071 [199] (B 19799071 (M 24097921 (D L) (D
  L)) (M 24097921 (D L) (D L))))))))))))))))) (W 1048447 [101] (B 1048447 (M 1212103 (M 2096893 (W 4193785 [239]
  (D (M 9859231 U (D (D (M 49209343 U (D (D (D (W 787349473 [191,233] (D L))))))))))) (W 4193785 [239] (D (M
  9859231 (D (D L)) (D (D L)))))) (M 1237441 (M 2096893 (W 2474881 [239] (B 2474881 U (D (M 9859231 U (M
  12050431 U (D (D (D (M 158392447 (D (W 633569785 [191,233] L)) (D (W 633569785 [191,233] L))))))))))) (W
  2474881 [239] (B 2474881 (D (M 9859231 (M 12050431 U (W 24100861 [181] (D (W 96403441 [641] (D (M 315495391 U
  (W 630990781 [233] (W 1261981561 [109] (M 2147483647 (D (W 7281099901 [9241,18049] (B 7281099901 L (M
  8588877823 L L)))) (D (W 7281099901 [18049] (B 7281099901 L L)))))))))))) (M 12050431 (W 24100861 [181] (B
  24100861 U (D (W 96403441 [641] (D (D (W 771227521 [191,233] L))))))) (W 24100861 [181] (D (W 96403441 [641]
  (D L))))))) (D (M 9859231 (M 12050431 (M 24100861 (D L) (D L)) (D (D L))) (M 12050431 (M 24100861 (D L) (D L))
  (D L))))))) (M 2096893 (W 4193785 [239] (W 8387569 [457] (M 9859231 (M 12050431 (M 19799071 (M 24100861 L L)
  (M 24100861 L L)) (W 19799071 [199] (B 19799071 L L))) (M 12050431 (M 19799071 L L) (W 19799071 [199] (B
  19799071 L L)))))) (W 4193785 [239] (W 8387569 [457] (M 9859231 (M 12050431 (M 19799071 L L) L) (M 12050431 L
  L))))))) (M 1212103 (D (W 4848409 [239] (D L))) (M 1237441 (W 2474881 [239] (B 2474881 (D (M 9859231 (M
  12050431 (W 24100861 [181,1531] L) (W 24097921 [181,1531] (B 24097921 L L))) (M 12050431 (W 24100861
  [181,1531] L) L))) (D (M 9859231 L L)))) (W 2474881 [239] (D (W 6749383 [457] (B 6749383 L L))))))))) (M
  524287 (M 1048447 (M 1048573 (M 1212103 (M 2096893 (D (D (W 16775137 [113] (W 24412447 [2971] (B 24412447 (D
  L) (D L)))))) (D (D (W 16775137 [113] (W 24412447 [2971] (B 24412447 L L)))))) (M 1237441 (M 2096893 (M
  2474881 (D (M 5978143 U (D (M 12050431 U (W 24100861 [113,181,2971] (D (W 96403441 [641] (D (M 228393343 (W
  456786685 [131] (M 532610821 (W 1065221641 [233] (M 1827146743 (M 2147477503 (M 2147483647 (D L) (D L)) (M
  2147483647 (D L) (D L))) (M 2147477503 (M 2147483647 (D L) (D L)) (M 2147483647 (D L) (D L))))) (W 1065221641
  [191,233] (M 1827146743 (M 2147477503 (M 2147483647 (M 4261412863 L L) (M 4261412863 L L)) L) (M 2147477503 L
  L))))) (W 456786685 [131,491] (M 532610821 (W 635961343 [233] (B 635961343 (W 1271922685 [109] (M 2147477503 L
  L)) (W 1271922685 [109] (M 2147477503 L L)))) (W 635961343 [191,233] (B 635961343 (W 1271922685 [109] (M
  2147477503 L L)) (W 1271922685 [109] (M 2147477503 L L))))))))))))))) (D (M 5978143 (D (D (D (W 95650273
  [2213] L)))) (D (M 12050431 (W 24100861 [113,2971] (B 24100861 (D (D L)) (D L))) (W 24100861 [113,2971] (D
  L))))))) (M 2474881 (D (M 5978143 (D (W 23912569 [181] (D L))) (D (M 12050431 (W 24100861 [113,181,2971] (B
  24100861 (D L) (D L))) (W 24100861 [113,181,2971] (D L)))))) (D (M 5978143 (D (D L)) (D (M 12050431 (W
  24100861 [113,2971] L) (W 24100861 [113,2971] L))))))) (W 2096893 [547] (B 2096893 (W 4193785 [233] (W 5978143
  [457] (B 5978143 (D (M 19799071 L L)) (D (M 12050431 (W 19799071 [113,2971] (B 19799071 L L)) (W 19799071
  [113,199,2971] (B 19799071 L L))))))) (W 4193785 [233] (W 5978143 [457] (B 5978143 (D L) (D L)))))))) (M
  1212103 (M 2096893 (D (D (W 16775137 [113] L))) (D (D (W 16775137 [113] L)))) (M 1237441 (M 2096893 (M 2474881
  (D (M 5978143 (D (M 16777183 (W 33554365 [181] L) (W 33554365 [181] L))) (D (M 12050431 (W 16777183 [113] (B
  16777183 (W 24100861 [181,2971] (B 24100861 L L)) (W 24100861 [181,2971] (B 24100861 L L)))) (W 16777183 [113]
  (B 16777183 (W 33554365 [181,2971] L) L)))))) (D (M 5978143 (D L) (D L)))) (M 2474881 (D (M 5978143 (D L) (D
  L))) (D (M 5978143 (D L) (D L))))) (W 2096893 [547] (B 2096893 (W 4193785 [233] (W 5978143 [457] (B 5978143 (D
  L) (D L)))) (W 4193785 [233] (W 5978143 [457] (B 5978143 (D L) (D L))))))))) (M 1048573 (M 1212103 (D (D (D
  L))) (M 1237441 (M 2474881 (D (M 5978143 (D L) (D L))) (D (M 5978143 (D L) (D L)))) (W 2474881 [547] (W
  4949761 [233] (W 5978143 [457] (B 5978143 (M 6749383 L L) (M 6749383 L (M 12050431 L L)))))))) (M 1212103 (D
  (D (D L))) (M 1237441 (M 2474881 (D (M 5978143 (D L) (D L))) (D (M 5978143 L L))) (W 2474881 [547] (W 4949761
  [233] (W 5978143 [457] (B 5978143 L L)))))))) (M 1048447 (M 1212103 (M 2096893 (D (D L)) (D L)) (M 1237441 (M
  2096893 (M 2474881 (D L) (D L)) (M 2474881 (D L) (D L))) (W 2096893 [547] (B 2096893 (W 4193785 [233] L) (W
  4193785 [233] L))))) (M 1212103 (D (D L)) (M 1237441 (M 2474881 (D L) (D L)) (W 2474881 [547] (W 4949761 [233]
  L))))))))))))))))) (M 13183 (D (W 52729 [103] (D (W 131071 [263] (B 131071 (W 262141 [139] (M 308101 (M 524287
  L L) (M 524287 L L))) (W 262141 [139] (M 308101 L L))))))) (M 26161 (W 52321 [103] (B 52321 (D (W 131071 [269]
  (B 131071 (W 262141 [139] L) (W 262141 [139] L)))) (D (M 131071 (W 262141 [139] L) (W 262141 [139] L))))) (W
  52321 [103] (D (W 131071 [227] (B 131071 (W 210943 [139] (B 210943 L L)) L))))))) (M 8191 (M 13183 (M 16381 (D
  (W 65521 [103,181] (W 131041 [263] (M 131071 (W 190753 [139] (B 190753 (D (M 524287 (D L) (D L))) (M 308101 (M
  524287 (W 1048573 [101] L) (W 1048573 [101] L)) (M 524287 (D L) (D L))))) (W 190753 [139] (B 190753 (D (M
  524287 (D L) L)) (M 308101 (M 524287 (W 1048573 [101] L) L) (M 524287 (D L) L)))))))) (D (W 65521 [103] (W
  131041 [263] (M 131071 (W 190753 [139] (B 190753 (M 262111 L L) (M 262111 L L))) (W 190753 [139] (B 190753 L
  L))))))) (M 16381 (M 26161 (W 52321 [103,181] (B 52321 (D (W 131071 [269] (B 131071 (W 262141 [139] (D L)) (W
  262141 [139] L)))) (D (M 131071 (W 262141 [139] L) (W 262141 [139] L))))) (W 52321 [103,181] (D (W 131071
  [227] (B 131071 (W 190753 [139] (B 190753 L L)) (W 190753 [139] (B 190753 L L))))))) (M 26161 (W 52321 [103]
  (B 52321 (D (W 131071 [269] (B 131071 (W 262111 [139] (B 262111 L L)) L))) (D (M 131071 L L)))) (W 52321 [103]
  (D L))))) (M 13183 (D (W 52729 [103] (D L))) (M 26161 (W 52321 [103] L) (W 52321 [103] L))))))) (D (D (M 6007
  (M 8191 (M 13183 (M 16381 (D L) (D L)) (M 16381 (M 26161 L L) (M 26161 L L))) (M 13183 (D L) (M 26161 L L)))
  (M 8191 (M 13183 (M 16381 (D L) (D L)) (M 16381 (M 26161 L L) (M 26161 L L))) (M 13183 (D L) (M 26161 L
  L))))))) (M 1471 (D (D (M 6007 (M 8191 (M 13183 (M 16381 (M 19423 (W 38845 [181] L) (W 38845 [181] L)) (M
  19423 (D L) (D L))) (M 16381 (M 19423 (M 26161 L L) (M 26161 L L)) (M 19423 (M 26161 L L) L))) (M 13183 (M
  19423 L L) (M 19423 L L))) (M 8191 (M 13183 (M 16381 (M 19423 (W 38845 [181] L) L) (M 19423 L L)) (M 16381 (M
  19423 L L) L)) (M 13183 (M 19423 L L) L))))) (D (D (M 6007 (M 8191 (M 13183 L L) (M 13183 L L)) (M 8191 (M
  13183 L L) L))))))) (M 823 (M 1213 (M 1471 (D (D (M 8191 (M 16381 (D (W 65521 [103,181] (D L))) (D (W 65521
  [103] L))) (D (D (W 65521 [103] L)))))) (M 2161 (D (M 8191 (M 16381 (D L) (D L)) (D (D L)))) (D (M 8191 (M
  8647 (M 16381 (M 17293 (W 34585 [181] L) (W 34585 [181] L)) (M 17293 (D L) L)) (M 16381 (D L) (D L))) (M 8647
  (D L) (D L)))))) (M 1471 (D (D (M 8191 (D L) (D L)))) (M 2161 (D (M 8191 (D L) (D L))) (D (M 8191 (M 8647 L (M
  16381 L L)) L))))) (M 1213 (M 1471 (D (D (M 8191 (M 13183 L L) (M 13183 L L)))) (M 2161 (D (M 8191 L L)) (D (M
  8191 L L)))) (M 1471 (D (D L)) (M 2161 (D (M 8191 L L)) (D (M 8191 L L))))))) (M 751 (M 823 (M 1471 (D (D (M
  6007 (M 8191 (D L) (D L)) (M 8191 (D L) (D L))))) (M 1747 (D (M 6007 (M 8191 (D L) L) (M 8191 (D L) L))) (D (M
  6007 (M 6991 L L) (M 6991 L L))))) (M 1471 (D (D L)) (M 1747 (D (M 6007 L L)) (D (M 6007 L L))))) (M 823 (M
  1471 (D (M 3571 (D L) (D L))) (M 1747 (D (D L)) (M 2161 (D L) (M 3571 (D L) (M 6991 L L))))) (M 1471 (D (M
  3571 L L)) (M 1747 (D L) (M 2161 (D L) (M 3571 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_86 : chk 257 c_86 [127,103,47,23,19,13,7,5,11,31,43,61,257] [367,151,37,17,3] 367 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_87 : T :=
  M 151 (D (M 367 (M 733 (M 751 (M 823 U (D (D (M 4831 (M 6007 (M 8191 (M 9661 (M 13183 U (M 16381 U (W 32761
  [139] (D (D (M 131071 U (M 210943 U (M 262111 U (W 524221 [173] (M 524287 (M 1048447 U (M 1048573 U (M 1237441
  (W 2474881 [1103] (B 2474881 U (D (D (W 16777183 [1531] (B 16777183 (D (W 67108729 [61] (D (M 158392447 (D L)
  (D L))))) (D (W 67108729 [61] (D L))))))))) (W 2474881 [751,1103] (D (W 6749383 [457] (B 6749383 (M 8806261 (M
  16777183 (W 33554365 [107] L) (W 33554365 [107] L)) (M 16777183 (D L) (D L))) (W 8806261 [227] (B 8806261 (W
  16777183 [1531] (B 16777183 (W 33554365 [107] L) (W 33554365 [107] L))) (W 16777183 [1531] (B 16777183 (M
  19799071 L L) (M 19799071 L L)))))))))))) (M 1048447 (M 1237441 (W 2096893 [1103] (B 2096893 (M 2474881 (D (D
  (D (W 39598081 [181] (W 79196161 [61] L))))) (D (D (D L)))) (M 2474881 (D (D (D L))) (D (D (D L)))))) (W
  2096893 [1103] (B 2096893 (W 4193785 [751] (W 8387569 [227,457] (M 8806261 (D L) (D L)))) (W 4193785 [751] (W
  8387569 [227,457] L))))) (M 1237441 (W 2474881 [1103] (B 2474881 (D (D L)) (D (D L)))) (W 2474881 [751,1103]
  (D L)))))))))))))) (M 13183 (M 16381 U (D (D (W 131041 [263] (M 131071 (M 154591 (M 262111 (M 524221 (M 524287
  (M 1048573 (M 1236727 (W 2473453 [1103] (B 2473453 (M 4194271 L L) (M 4194271 L L))) (W 2473453 [1103] L)) (M
  1236727 (W 2473453 [1103] L) (W 2473453 [1103] L))) (D (M 1236727 (W 2473453 [1103] L) (W 2473453 [1103] L))))
  (M 524287 (M 1048573 (M 1236727 (W 2473453 [1103] L) (W 2473453 [1103] L)) (M 1236727 (W 2473453 [1103] L) (W
  2473453 [1103] L))) (D (M 1236727 (W 2473453 [1103] L) (W 2473453 [1103] L))))) (D (M 524287 (M 1048447 (M
  1048573 (M 1236727 (W 2096893 [1103] (B 2096893 L L)) (W 2096893 [1103] (B 2096893 L L))) (M 1236727 (W
  2096893 [1103] (B 2096893 L L)) (W 2096893 [1103] (B 2096893 L L)))) (M 1048573 (M 1236727 (W 2473453 [1103]
  L) (W 2473453 [1103] L)) (M 1236727 (W 2473453 [1103] L) (W 2473453 [1103] L)))) (M 1048447 L L)))) (M 262111
  (M 524221 (M 524287 (M 1048573 (W 2097145 [1103] L) (W 2097145 [1103] L)) (D L)) (M 524287 (M 1048573 (W
  2097145 [1103] L) (W 2097145 [1103] L)) (D L))) (D (M 524287 (M 1048447 L L) (M 1048447 L L))))) (M 154591 (M
  262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (D (M 524287 (M 1048447 L L) (M 1048447 L
  L)))) (M 262111 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (D L)))))))) (M 16381 (D (W 65521
  [181] (D (M 131071 (M 154591 (M 210943 (D (M 524287 (D L) (D L))) (D (M 524287 (D L) L))) (M 210943 (D (M
  524287 (D L) L)) (D (M 524287 L L)))) (M 154591 (M 210943 (D L) (D L)) (M 210943 (D L) (D L))))))) (D (D (D (M
  131071 (M 154591 (M 210943 L L) (M 210943 L L)) (M 154591 L L)))))))) (M 9661 (M 13183 (W 26365 [139] (D (D (W
  131071 [263] (B 131071 (D (W 524281 [173] L)) (D L)))))) (W 26365 [139] (D (D L)))) (M 13183 (D (D (D L))) (D
  (D L))))) (M 8191 (M 9661 (M 13183 (M 16381 (W 32761 [139] (W 65521 [181] (W 131041 [263] (M 131071 (D (W
  524281 [173] (M 524287 (D L) (D L)))) (D (W 524281 [173] L)))))) (W 32761 [139] (D (W 131041 [263] (M 131071
  (M 262111 L L) (M 262111 L L)))))) (M 16381 (W 32761 [139] (W 65521 [181] (D L))) (W 32761 [139] (D (D L)))))
  (M 13183 (M 16381 (D (W 65521 [181] (W 131041 [263] L))) (D (D (W 131041 [263] L)))) (M 16381 (D (W 65521
  [181] (D L))) (D (D L))))) (M 9661 (M 13183 (W 26365 [139] (D (D L))) (W 26365 [139] (D L))) (M 13183 (D (D
  L)) (D (D L)))))) (M 6007 (M 8191 (M 13183 (M 16381 (D (W 65521 [181] (W 131041 [263] L))) (D (D L))) (M 16381
  (D (W 65521 [181] L)) (D (D L)))) (M 13183 (D (D L)) (D (D L)))) (M 8191 (M 13183 (M 16381 (D (W 65521 [181]
  L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D L))) (M 13183 (D L) (D L)))))))) (M 823 (D (D (M 4831 (M 8191
  (M 9661 (M 16381 (W 32761 [139] (W 65521 [181] L)) (W 32761 [139] (D L))) (M 16381 (D (W 65521 [181] L)) (D (D
  L)))) (M 9661 (D (W 38641 [139] L)) (D (D L)))) (M 8191 (M 16381 (M 28387 L L) (M 28387 L L)) (D (M 28387 L
  L)))))) (D (D (M 4831 (M 8191 (M 9661 L L) L) (M 8191 L L)))))) (M 751 (M 823 (D (D (M 4831 (M 6007 (M 8191 (M
  9661 (M 11743 (M 16381 (W 32761 [139] (W 65521 [181] (D (M 131071 U (D (W 524281 [173] (M 524287 (M 1048573 (M
  1685503 (W 3371005 [233] (D (D L))) (W 3371005 [233] (D L))) (M 1685503 (W 3371005 [233] (D L)) (W 3371005
  [233] (D L)))) (D (M 1685503 (W 3371005 [233] L) (W 3371005 [233] L)))))))))) (W 32761 [139] (D (D (M 131071
  (M 262111 (W 524221 [173] L) (W 524221 [173] L)) (M 262111 L L)))))) (M 16381 (W 32761 [139] (W 65521 [181] (D
  (M 131071 (D L) (D L))))) (W 32761 [139] (D (D L))))) (M 11743 (M 16381 (D (W 65521 [181] (D L))) (D (D (D
  L)))) (M 16381 (D (W 65521 [181] (D L))) (D (D L))))) (M 9661 (M 11743 (W 23485 [139] (D (D L))) (W 23485
  [139] (D L))) (M 11743 (D (D L)) (D (D L))))) (M 8191 (M 9661 (M 11743 (M 16381 (W 32761 [139] (W 65521 [181]
  (D L))) (W 32761 [139] (D L))) (M 16381 (W 32761 [139] (W 65521 [181] L)) (W 32761 [139] (D L)))) (M 11743 (M
  16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D (D L))))) (M 9661 (M 11743 (W 23485
  [139] (D L)) (W 23485 [139] (D L))) (M 11743 (D (D L)) (D L))))) (M 6007 (M 8191 (M 11743 (M 16381 (D (W 65521
  [181] L)) (D (D L))) (M 16381 (D (W 65521 [181] L)) (D L))) (M 11743 (D (D L)) (D L))) (M 8191 (M 11743 (M
  16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 11743 (D L) (D L))))))) (D (D (M 4831 (M 6007 (M 8191 (M 9661 (M
  11743 L L) L) L) (M 8191 (M 9661 L L) L)) (M 6007 (M 8191 (M 11743 L L) L) (M 8191 L L)))))) (M 823 (D (D (M
  4831 (M 8191 L L) (M 8191 L L)))) (D (D (M 4831 L L)))))) (D (M 751 (M 823 (M 1471 (D (M 4831 L L)) (D (M 4831
  L L))) (M 1471 (D (M 4831 L L)) (D L))) (M 823 (M 1471 (D L) (M 2161 (D L) (D L))) (M 1471 (D L) (M 2161 L
  L))))))) (D (M 367 (M 607 (M 733 (M 751 (M 823 (M 1213 (D (D L)) (D (D L))) (M 1213 (D (D L)) (D L))) (M 823
  (M 1213 (D (D L)) (D L)) (M 1213 (D L) (D L)))) (M 751 (M 823 (M 1213 (D (D L)) (D L)) (M 1213 (D L) (D L)))
  (M 823 (M 1213 (D L) (D L)) (M 1213 (D L) (D L))))) (M 733 (M 751 (M 823 (D (D L)) (D (D L))) (M 823 (D L) (D
  L))) (M 751 (M 823 (D L) (D L)) (M 823 (D L) (D L))))) (M 607 (M 751 (M 823 (M 1213 (M 1471 (D L) (D L)) (M
  1471 (D L) L)) (M 1213 (M 1471 (D L) L) (M 1471 L L))) (M 823 (M 1213 (M 1471 L L) (M 1471 L L)) (M 1213 L
  L))) (M 751 (M 823 (M 1471 L L) (M 1471 L L)) (M 823 (M 1471 L L) (M 1471 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_87 : chk 257 c_87 [103,47,23,19,13,7,5,11,31,43,61,257] [127,37,17,3] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_88 : T :=
  M 127 (M 151 (D (M 367 (M 733 (M 751 (D (M 1663 (D (M 4831 (M 6007 (M 8191 (M 9661 (M 16381 L L) (M 16381 L
  L)) (M 9661 (D L) (D L))) (M 8191 (M 9661 (M 16381 L L) (M 16381 L L)) (M 9661 L L))) (M 6007 (M 8191 (D L) (D
  L)) (M 8191 (D L) L)))) (M 3301 (M 4831 (M 6007 (M 8191 (M 9661 L L) L) (M 8191 L L)) (M 6007 (M 8191 L L) L))
  (M 4831 (M 6007 (M 8191 (M 9661 L L) L) (M 8191 L L)) (M 6007 (M 8191 L L) L))))) (D (M 1663 (D (M 4831 L L))
  (M 3301 (M 4831 L L) (M 4831 L L))))) (M 751 (D (M 1663 (D (M 4831 L L)) (M 3301 (M 4831 L L) (M 4831 L L))))
  (D (M 1663 (D L) (M 3301 L L))))) (D (M 751 (M 1471 (M 1663 (D L) (M 3301 L L)) (M 1663 (D L) (M 3301 L L)))
  (M 1471 (M 1663 (D L) (M 3301 L L)) (M 1663 (M 2161 L L) (M 2161 L L))))))) (D (M 367 (M 607 (M 733 (M 751 (M
  1213 (M 1663 (D L) (M 3301 L L)) (M 1663 (D L) (M 3301 L L))) (M 1213 (M 1663 (D L) (M 3301 L L)) (M 1663 (D
  L) L))) (M 751 (M 1213 (M 1663 (D L) (M 3301 L L)) (M 1663 (D L) L)) (M 1213 (M 1663 L L) (M 1663 L L)))) (M
  733 (M 751 (D (M 1663 L L)) (D L)) (M 751 (D L) (D L)))) (M 607 (M 751 (M 1213 (M 1471 L L) (M 1471 L L)) (M
  1213 L L)) (M 751 (M 1471 L L) (M 1471 L L)))))) (M 151 (D (M 367 (M 733 (M 751 (D L) (D L)) (M 751 (D L) (D
  L))) (D (M 751 (M 1471 L L) (M 1471 L L))))) (D (M 367 (M 607 (M 733 L L) (M 733 L L)) (M 607 L L))))
set_option maxHeartbeats 20000000 in
theorem hc_88 : chk 257 c_88 [47,23,19,13,7,5,11,31,43,61,257] [103,37,17,3] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_89 : T :=
  D (M 103 (M 113 (M 127 (D (M 367 (M 733 (M 823 (D L) (D L)) (M 823 (D L) (D L))) (D L))) (D (M 367 (D L) (D
  L)))) (M 127 (M 137 (M 151 (D (M 547 (M 823 (M 1093 (D L) (D L)) (M 1093 (D L) (D L))) (M 823 (D L) (D L))))
  (D (M 547 (M 607 (M 823 (M 1093 L L) L) (M 823 L L)) (M 607 (M 823 L L) (M 823 L L))))) (M 151 (M 191 (M 367
  (M 733 (M 823 (D L) (D L)) (M 823 (D L) (D L))) (D (M 823 (M 1471 L L) (M 1471 L L)))) (M 367 (M 383 (M 733 (M
  823 (M 1531 L L) (M 1531 L L)) (M 823 (M 1531 L L) (M 1531 L L))) (M 617 (M 733 (D L) (D L)) (M 733 (M 761 (M
  823 (D L) (D L)) (M 823 (M 1523 L L) (M 1523 L L))) (M 761 (M 823 (D L) L) (M 823 (M 1523 L L) (M 1523 L
  L)))))) (M 383 (D (M 823 (M 1471 L L) (M 1471 L L))) (M 617 (D L) (M 761 L L))))) (M 191 (M 367 (M 607 (M 733
  (M 823 (M 1213 L L) (M 1213 L L)) (M 823 (M 1213 L L) (M 1213 L L))) (M 733 (M 823 (D L) (D L)) (M 823 (D L)
  L))) (M 607 (M 823 L L) (M 823 L L))) (M 227 (M 367 (D L) (D L)) (M 367 (M 383 (M 607 (M 733 (M 823 (M 1213 L
  L) L) (M 823 L L)) (M 733 L L)) (M 607 (M 617 L (M 733 L L)) L)) (M 383 (M 607 (M 823 L L) L) (M 607 L
  L))))))) (M 137 (M 151 (D (M 547 (M 823 L L) L)) (D (M 547 L L))) (M 151 (M 191 (M 367 (D L) (D L)) (M 367 (M
  383 (M 733 L L) (M 617 L L)) (M 383 (D L) (M 617 L L)))) (M 191 (M 367 (M 607 L L) (M 607 L L)) (M 227 (M 367
  (D L) L) (M 367 (M 383 (M 607 L L) (M 607 L L)) L))))))) (M 113 (M 127 (D (M 367 (D L) (D L))) (D (M 367 L
  L))) (M 127 (M 137 (M 151 (D (M 547 (D L) (D L))) (D (M 547 L L))) (M 151 (M 191 (M 367 (D L) (D L)) (M 311 (M
  367 (D L) (D L)) (M 367 (M 383 (M 733 L L) (M 733 L L)) (M 383 (D L) (M 761 L L))))) (M 191 (M 367 (M 607 L L)
  (M 607 L L)) (M 227 (M 367 (D L) (D L)) (M 311 (M 367 (M 607 L L) (M 607 L L)) (M 367 (M 383 (M 607 L L) (M
  607 L L)) (M 383 (M 607 L L) (M 607 L L)))))))) (M 137 (M 151 (D (M 547 L L)) (D L)) (M 151 (M 191 (M 367 (D
  L) (D L)) (M 311 L (M 367 L L))) (M 191 (M 367 L L) (M 227 (M 367 L L) (M 311 L L))))))))
set_option maxHeartbeats 20000000 in
theorem hc_89 : chk 257 c_89 [23,19,13,7,5,11,31,43,61,257] [47,37,17,3] 47 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_90 : T :=
  M 37 (M 47 (M 73 (M 103 (M 127 (M 191 (D (M 751 (M 823 U (D (D (M 6007 (M 8191 (M 9343 (M 13183 (M 16381 U (D
  (D (W 131041 [263] (M 131071 (W 262111 [131] (B 262111 (M 388111 (M 524221 (M 524287 (M 776221 (M 1048573 (W
  2097145 [331] L) (W 2097145 [331] L)) (M 1048573 L L)) (M 776221 (W 1552441 [331] L) (W 1552441 [331] L))) (M
  524287 (M 776221 (M 1048573 L L) (M 1048573 L L)) (M 776221 L L))) (M 524221 (M 524287 (D L) (D L)) (M 524287
  (D L) (D L)))) (M 388111 (M 524287 (M 776221 (M 1048447 L L) L) (M 776221 L L)) (M 524287 (M 1048447 L L) (M
  1048447 L L))))) (W 262111 [131] (B 262111 (M 388111 (M 524221 L L) (M 524221 (M 524287 (D L) (D L)) L)) (M
  388111 (M 524287 L L) (M 524287 (M 1048447 L L) L))))))))) (M 16381 (M 26161 (W 52321 [181] (B 52321 U (D (M
  131071 (W 262141 [131] (D (M 524287 (M 1048573 (W 2097145 [233,331] (W 4194271 [709] (B 4194271 (W 8388541
  [1447] (M 13394431 L L)) (W 8388541 [1447] L)))) (W 2097145 [233,331] (W 4194271 [709] (B 4194271 (W 8388541
  [1447] L) (W 8388541 [1447] L))))) (D (W 2097145 [233,331] (W 4194271 [709] (B 4194271 L L))))))) (W 262141
  [131] (D (M 524287 (M 1048573 (W 2097145 [233,331] L) (W 2097145 [233,331] L)) (D (W 2097145 [233,331]
  L))))))))) (W 52321 [181] (M 78691 (M 131071 (D (D L)) (D (D L))) (W 131071 [227] (B 131071 (W 210943 [131] (B
  210943 (M 388111 (M 524287 (M 776221 L L) L) (M 524287 (D L) L)) (M 388111 (M 524287 L L) (M 524287 L L)))) (W
  210943 [131] (B 210943 (M 388111 L L) (M 388111 L L)))))))) (M 26161 (M 52321 (D (W 131071 [269] (B 131071 (W
  262111 [131] (B 262111 (D L) (D L))) (W 262111 [131] (B 262111 (D L) L))))) (D (M 131071 (W 262111 [131] (B
  262111 L L)) (W 262111 [131] (B 262111 L L))))) (D (M 78691 (M 131071 (M 262111 L L) (M 262111 L L)) (W 131071
  [227] (B 131071 (W 210943 [131] (B 210943 L L)) (W 210943 [131] (B 210943 L L))))))))) (M 13183 (M 16381 (M
  18541 (W 37081 [181] (D (W 131071 [263] (B 131071 (W 262141 [131] (D (M 524287 (D L) (D L)))) (W 262141 [131]
  (D L)))))) (W 37081 [181] (D (M 74167 (W 131071 [263] (B 131071 (W 262141 [131] (D L)) (W 262141 [131] L))) (W
  131071 [263] (B 131071 (M 149503 (W 299005 [131] L) (W 223087 [131] (B 223087 (D L) (W 388111 [241] (B 388111
  L L))))) (M 149503 (W 299005 [131] L) (W 223087 [131] (B 223087 L L))))))))) (M 18541 (D (D (W 131071 [263] (B
  131071 (W 262111 [131] (B 262111 L L)) (W 262111 [131] (B 262111 L L)))))) (D (D (M 74167 (W 131071 [263] (B
  131071 (W 262111 [131] (B 262111 L L)) L)) (W 131071 [263] (B 131071 (M 149503 L L) L))))))) (M 16381 (M 18541
  (W 37081 [181] (D (M 78691 (M 131071 (D L) (D L)) (M 131071 (W 210943 [131] (B 210943 L L)) (W 210943 [131] (B
  210943 L L)))))) (M 26161 (W 52321 [181] (B 52321 (D (W 131071 [269] (B 131071 (M 149503 (W 299005 [131] L) (W
  223087 [131] (B 223087 L L))) (M 149503 L L)))) (D (M 131071 (M 149503 (W 299005 [131] L) L) L)))) (W 52321
  [181] (M 74167 (M 78691 (M 131071 L L) (M 131071 L L)) (M 78691 (M 131071 L L) (W 131071 [227] (B 131071 L
  L))))))) (M 18541 (D (D (M 78691 (M 131071 L L) (M 131071 L L)))) (M 26161 (M 52321 (D L) (D L)) (D (M 74167 L
  L))))))) (M 9343 (M 13183 (D (D (D L))) (M 26161 (M 52321 (D L) (D L)) (D (M 78691 L L)))) (M 13183 (M 18541
  (D (D L)) (D (D L))) (M 18541 (D (D L)) (M 26161 (D L) (D L)))))) (M 8191 (M 9343 (M 13183 (M 16381 (D (W
  65521 [181] (W 131041 [263] L))) (D (D (W 131041 [263] L)))) (M 16381 (M 26161 (W 52321 [181] (B 52321 (D L)
  (D L))) (W 52321 [181] (M 78691 L L))) (M 26161 (M 52321 (D L) (D L)) (D (M 78691 L L))))) (M 13183 (M 16381
  (M 18541 (W 37081 [181] (D L)) (W 37081 [181] (D L))) (M 18541 (D (D L)) (D (D L)))) (M 16381 (M 18541 (W
  37081 [181] (D L)) (M 26161 (W 52321 [181] L) (W 52321 [181] L))) (M 18541 (D (D L)) (M 26161 (D L) (D L))))))
  (M 9343 (M 13183 (D (D L)) (M 26161 (D L) (D L))) (M 13183 (M 18541 (D L) (D L)) (M 18541 (D L) (M 26161 L (D
  L)))))))))) (M 823 (D (D (D (M 8191 (M 9343 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 13723 (M 16381 (D (W
  65521 [181] L)) (D L)) (M 16381 (M 18541 (W 37081 [181] L) (W 37081 [181] L)) (M 18541 (D L) (D L))))) (M 9343
  (D (D L)) (M 13723 (D L) (M 18541 (D L) (D L)))))))) (D (D (D (M 8191 (M 9343 (M 13183 L L) L) L))))))) (M 281
  (D (M 823 (M 1123 (D (D (M 8191 (M 9343 (M 16381 L L) (M 16381 L L)) (M 9343 L L)))) (D (D (M 8191 L L)))) (M
  1123 (D (D (M 8191 L L))) (D (D L))))) (M 383 (M 751 (M 823 (M 1531 (M 3061 (M 6007 (M 6121 (M 8191 (M 9343 (M
  12241 (M 16381 (M 24481 (W 48961 [181] (D L)) (W 48961 [181] (D L))) (M 24481 (D (D L)) (D (D L)))) (M 16381
  (D (W 65521 [181] L)) (D (D L)))) (M 12241 (M 16381 (M 18541 (M 24481 (W 48961 [181] (D L)) (W 48961 [181] (D
  L))) (M 24481 (W 48961 [181] (M 74167 L L)) (W 48961 [181] L))) (M 18541 (M 24481 (D L) (D L)) (M 24481 (D L)
  (D L)))) (M 16381 (M 18541 (W 37081 [181] (D L)) (W 37081 [181] (D L))) (M 18541 (D L) (D L))))) (M 9343 (M
  12241 (M 24481 (D L) (D L)) (D (D L))) (M 12241 (M 18541 (M 24481 (D L) (D L)) (M 24481 (D L) (D L))) (M 18541
  (D L) (D L))))) (M 8191 (M 9343 (M 16381 (D (W 65521 [181] L)) (D L)) (M 16381 (M 18541 (W 37081 [181] L) (W
  37081 [181] L)) (M 18541 (D L) (D L)))) (M 9343 (D (D L)) (M 18541 L L)))) (M 6121 (M 8191 (M 9343 (M 12241 (M
  16381 (M 24481 (W 48961 [181] L) (W 48961 [181] L)) (M 24481 (D L) (D L))) (M 16381 (D (W 65521 [181] L)) (D
  L))) (M 12241 (M 16381 (M 18541 (M 24481 (W 48961 [181] L) (W 48961 [181] L)) (M 24481 (W 48961 [181] L) (W
  48961 [181] L))) (M 18541 (M 24481 (D L) (D L)) (M 24481 (D L) (D L)))) (M 16381 (M 18541 (W 37081 [181] L) (W
  37081 [181] L)) (M 18541 (D L) (D L))))) (M 9343 (M 12241 (D L) (D L)) (M 12241 (M 18541 (M 24481 L L) (M
  24481 L L)) (M 18541 L L)))) (M 8191 (M 9343 (M 16381 (D L) (D L)) (M 16381 (M 18541 (W 37081 [181] L) (W
  37081 [181] L)) (M 18541 (D L) (D L)))) (M 9343 (D L) (M 18541 L L))))) (M 6007 (M 8191 (M 9343 (M 16381 (D L)
  (D L)) (M 16381 (M 18541 L L) (M 18541 L L))) (M 9343 (D L) (M 18541 L L))) (M 8191 (M 9343 (M 16381 (D L) L)
  (M 16381 L L)) (M 9343 (D L) (M 18541 L L))))) (D (M 6007 (M 8191 (M 9343 (M 16381 L L) (M 16381 L L)) L) (M
  8191 (M 9343 (M 16381 L L) L) L)))) (M 1531 (M 3061 (M 6007 (M 6121 (M 8191 (M 9343 (M 12241 L L) (M 12241 L
  L)) L) (M 8191 (M 9343 L L) L)) (M 6121 (M 8191 (M 9343 L L) L) (M 8191 L L))) (M 6007 (M 8191 L L) L)) (D (M
  6007 L L)))) (M 823 (M 1531 (M 3061 (M 6121 (M 8191 L L) (M 8191 L L)) (D L)) (D (D L))) (M 1531 (M 3061 (D L)
  (D L)) (D (D L))))) (M 563 (M 823 (D (M 2251 (D L) (D L))) (D (M 2251 (D L) (D L)))) (M 617 (M 751 (D (M 2467
  (D L) (D L))) (D (M 2467 L L))) (M 751 (M 761 (M 823 (D (D (M 6007 L L))) (D (D L))) (M 823 (M 1523 (D (M 6007
  L L)) (D (M 4937 L L))) (M 1523 (D L) (D L)))) (M 761 (M 823 (D (D L)) (D (D L))) (M 823 (M 1523 (D L) (D L))
  (M 1523 (D L) (D L)))))))))) (M 191 (D (M 751 (M 823 (D (D L)) (D L)) (M 823 (D L) (D L)))) (M 281 (D (M 823
  (M 1123 L L) (M 1123 L L))) (M 383 (M 751 (M 823 (M 1531 L L) (M 1531 L L)) (M 823 (M 1531 L L) (M 1531 L L)))
  (M 563 (M 823 (D L) L) (M 617 (M 751 (D L) (D L)) (M 751 (M 823 (D L) (D L)) (M 823 (D L) L)))))))) (M 127 (M
  191 (D (M 751 (D L) (D L))) (M 281 (D (D L)) (M 311 (D (M 751 (D L) (D L))) (M 383 (M 751 (D L) (D L)) (M 563
  (D L) (M 751 (M 761 (D L) (D L)) (M 761 (D L) (D L)))))))) (M 191 (D (M 751 L L)) (M 281 (D L) (M 311 (D L) (M
  383 (M 751 L L) (M 563 L L))))))) (M 103 (M 127 (M 191 (D (M 751 (M 823 (D L) (D L)) (M 823 (D L) (D L)))) (M
  281 (D (M 823 L L)) (M 383 (M 751 (M 823 (M 1531 L L) (M 1531 L L)) (M 823 (M 1531 L L) L)) (M 443 (M 751 L L)
  (M 563 (M 823 L L) (M 617 (M 751 L L) (M 751 L L))))))) (M 191 (D (M 751 L L)) (M 281 (D L) (M 383 (M 751 L L)
  (M 443 L L))))) (M 127 (M 191 (D (M 751 L L)) (M 281 (D L) (M 311 (D L) (M 383 (M 751 L L) (M 443 L (M 563 L
  L)))))) (M 191 (D L) (M 281 (D L) (M 311 L (M 383 L L))))))) (M 71 (M 73 (M 103 (M 127 (D (M 283 (D (M 823 (D
  L) (D L))) (D (M 823 (D L) (D L))))) (D (M 283 (D L) (D L)))) (M 127 (D (M 283 (D (D L)) (D L))) (D (M 283 (D
  L) (D L))))) (M 103 (M 127 (D (M 283 (D L) (D L))) (D (M 283 (D L) L))) (M 127 (D (M 283 (D L) (D L))) (D
  L)))) (M 73 (M 103 (M 127 (M 191 (D (M 383 (D L) (M 617 L L))) (D (M 383 (M 617 L L) (M 617 L L)))) (M 191 (D
  (M 383 (D L) (M 617 L L))) (D L))) (M 127 (M 191 (M 311 (D L) (M 383 (D L) (M 761 L L))) (M 233 (D L) (M 311
  (M 383 L L) (M 383 (M 761 L L) L)))) (M 191 (M 311 L L) (M 233 L (M 311 L L))))) (M 103 (M 127 (M 191 (D (M
  383 (D L) (M 443 L L))) (D L)) (M 191 (D L) (D L))) (M 127 (M 191 (M 311 L L) (M 233 L (M 311 L L))) (M 191 (M
  311 L L) (M 233 L L))))))) (M 47 (D (M 103 (M 113 (M 127 (D (D L)) (D L)) (M 127 (M 151 (M 191 (D (M 751 L L))
  (M 281 (D L) (M 383 L L))) (M 191 (D L) (M 227 (D L) (M 281 L (M 383 L L))))) (M 151 (M 191 (D L) (M 281 L L))
  (M 191 (D L) (M 227 L L))))) (M 113 (M 127 (D L) (D L)) (M 127 (M 151 (M 191 (D L) (M 281 L L)) (M 191 (D L)
  (M 227 (D L) (M 281 L L)))) (M 151 (M 191 (D L) (M 281 L L)) (M 191 (D L) L)))))) (M 71 (M 103 (M 127 (M 151
  (M 283 L L) (M 283 L L)) (M 151 (M 283 L L) (M 283 L L))) (M 127 (M 151 (M 283 L L) (M 283 L L)) (M 151 (M 283
  L L) L))) (M 103 (M 113 (M 127 (M 191 (D L) (D L)) (M 191 L L)) (M 127 (M 151 (M 191 (D L) (D L)) (M 191 (M
  227 L L) (M 227 L L))) (M 151 (M 191 L L) (M 191 L L)))) (M 113 (M 127 (M 191 L L) (M 191 L L)) (M 127 (M 151
  (M 191 (M 311 L L) (M 233 L L)) (M 191 (M 227 L L) L)) (M 151 (M 191 L L) L))))))
set_option maxHeartbeats 20000000 in
theorem hc_90 : chk 257 c_90 [19,13,7,5,11,31,43,61,257] [23,17,3] 23 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_91 : T :=
  M 23 (M 29 (D (M 103 (M 127 (D (M 367 L L)) (D L)) (M 127 (D L) (D L)))) (M 47 (M 79 (M 103 (M 127 (M 157 (M
  313 (M 367 (D L) (D L)) (M 367 (D L) (D L))) (D (M 367 L L))) (M 157 (D L) (D L))) (M 127 (M 157 (D L) (D L))
  (M 157 (D L) (D L)))) (M 103 (M 127 (M 229 (D L) (M 367 L L)) (M 229 L L)) (M 127 (M 229 L L) (M 229 L L))))
  (M 59 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 79 (M 103 (M 127 (M 137 (M 157 (D L) (D L)) (M 157 (M
  191 (M 313 L L) (M 313 L L)) (M 191 (M 367 L L) (M 367 L L)))) (M 137 (M 157 (D L) L) (M 157 (M 191 (M 313 L
  L) L) (M 191 L L)))) (M 127 (M 137 (M 157 (D L) (D L)) (M 157 (M 191 (M 313 L L) (M 311 L L)) (M 191 (M 367 L
  L) L))) (M 137 L (M 157 (M 191 L L) L)))) (M 103 (M 127 (M 137 (D L) (M 191 (M 229 L L) L)) (M 137 L (M 191 L
  L))) (M 127 (M 137 (D L) (M 191 L L)) (M 137 L L))))))) (M 29 (M 47 (D (M 103 (M 127 (D L) (D L)) (M 127 (D L)
  L))) (D (M 103 (M 127 (M 173 L L) L) L))) (M 47 (M 59 (M 103 (M 127 (D L) L) L) (M 79 (M 103 (M 127 (M 157 (M
  191 L L) (M 191 L L)) (M 157 L L)) (M 127 (M 157 L L) L)) (M 103 (M 127 (M 191 L L) L) (M 127 (M 191 L L)
  L)))) (M 59 (M 103 L L) (M 71 (M 79 (M 103 L L) (M 103 L L)) (M 79 (M 103 (M 127 (M 157 L L) L) L) (M 89 L
  L))))))
set_option maxHeartbeats 20000000 in
theorem hc_91 : chk 257 c_91 [13,7,5,11,31,43,61,257] [19,17,3] 19 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_92 : T :=
  M 17 (M 19 (M 37 (M 67 (M 73 (M 127 (M 223 (D L) (D L)) (M 223 (D L) L)) (M 127 (M 223 (D L) (D L)) (M 223 L
  L))) (M 73 (M 127 (M 223 (M 271 L L) L) (M 223 L L)) (M 127 (M 223 L L) (M 223 L L)))) (M 67 (M 127 (M 151 (M
  223 L L) L) L) (M 127 L L))) (D (M 67 (M 79 (M 127 L L) L) L))) (M 19 (M 23 (M 37 (M 41 (M 73 (M 127 (M 163 (D
  L) (D L)) (M 163 (D L) (D L))) (M 127 (M 163 (D L) (D L)) (M 163 (D L) L))) (M 47 (M 73 (M 127 (M 223 (M 367 L
  L) (M 367 L L)) (M 223 (M 367 L L) L)) (M 127 (M 223 (M 367 L L) (M 367 L L)) (M 223 L L))) (M 73 (M 83 (M 127
  (D L) (D L)) (M 127 (M 137 (M 223 L L) (M 167 (D L) (M 191 (M 223 (M 367 L L) L) (M 223 L L)))) (M 137 (M 223
  L L) (M 167 L L)))) (M 83 (M 127 (D L) (D L)) (M 127 (M 137 (M 223 L L) (M 167 L (M 191 L L))) (M 137 L
  L)))))) (M 41 (D (M 127 (M 151 (M 163 (D L) L) L) L)) (M 47 (D (M 127 (M 151 (M 223 L L) (M 223 L L)) L)) (M
  83 (M 127 L L) (M 113 L L))))) (M 37 (M 41 (M 47 (M 73 (M 127 (M 163 (D L) (D L)) (M 163 L L)) (M 127 (M 163 L
  L) L)) (M 73 (M 127 (M 163 L L) L) (M 127 L L))) (M 47 (M 73 (M 83 (M 127 (D L) L) (M 127 (M 167 L L) L)) (M
  83 (M 127 (D L) L) (M 127 (M 167 L L) L))) (M 71 (M 73 (M 127 L L) (M 127 L L)) (M 73 (M 83 (M 127 L L) (M 127
  L L)) (M 83 L (M 127 L L)))))) (M 41 (M 47 (D L) (D L)) (M 47 (M 83 L (M 113 L L)) (M 71 L (M 83 L L)))))) (M
  23 (M 29 (D (D L)) (M 41 (M 79 L L) (M 47 (M 79 (M 127 L L) (M 127 L L)) (M 59 (D L) (M 79 L L))))) (M 29 (M
  41 (D L) (M 47 (D L) (M 83 L L))) (M 41 (M 47 (M 79 L L) (M 59 L L)) (M 47 (M 59 L (M 79 L L)) (M 59 L L))))))
set_option maxHeartbeats 20000000 in
theorem hc_92 : chk 257 c_92 [7,5,11,31,43,61,257] [13,3] 13 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_93 : T :=
  D (M 17 (M 19 (D L) (D L)) (M 19 (M 23 (M 37 (M 47 (M 73 L L) L) (M 47 L L)) (M 37 (M 47 L L) L)) (M 23 (M 29
  (D L) (M 47 L L)) (M 29 L (M 47 L L)))))
set_option maxHeartbeats 20000000 in
theorem hc_93 : chk 257 c_93 [5,11,31,43,61,257] [7,3] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
def c_94 : T :=
  M 7 (M 13 (M 17 (M 23 (D (M 67 L L)) (D L)) (M 23 (D L) (D L))) (M 17 (M 23 (D L) (M 41 L L)) (M 23 (M 41 L L)
  (M 41 L L)))) (D (M 17 (M 23 L L) (M 23 L L)))
set_option maxHeartbeats 20000000 in
theorem hc_94 : chk 257 c_94 [11,31,43,61,257] [5,3] 5 = true := by decide +kernel


-- Section 8. Main step proof.

set_option maxHeartbeats 20000000 in
theorem kill_mod4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 5) (hs : St P [5, 31, 61] [3] 3) : False := by
  exact sound C c_0 [5, 31, 61] [3] 3 hc_0 hs

set_option maxHeartbeats 20000000 in
theorem kill_mod8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 17) (hs : St P [17, 31, 61] [3] 3) : False := by
  refine stepW C (N' := 5) (F := []) (by decide +kernel) (fun hs => ?_) hs
  refine branch (y := 5) (by decide) (fun hs => ?_) (fun hs => ?_) hs
  ·
    refine stepW C (N' := 7) (F := []) (by decide +kernel) (fun hs => ?_) hs
    refine branch (y := 7) (by decide) (fun hs => ?_) (fun hs => ?_) hs
    ·
      refine stepW C (N' := 11) (F := []) (by decide +kernel) (fun hs => ?_) hs
      refine branch (y := 11) (by decide) (fun hs => ?_) (fun hs => ?_) hs
      ·
        refine stepW C (N' := 13) (F := []) (by decide +kernel) (fun hs => ?_) hs
        refine branch (y := 13) (by decide) (fun hs => ?_) (fun hs => ?_) hs
        ·
          refine stepW C (N' := 19) (F := []) (by decide +kernel) (fun hs => ?_) hs
          refine branch (y := 19) (by decide) (fun hs => ?_) (fun hs => ?_) hs
          ·
            refine stepW C (N' := 23) (F := []) (by decide +kernel) (fun hs => ?_) hs
            refine branch (y := 23) (by decide) (fun hs => ?_) (fun hs => ?_) hs
            ·
              refine stepW C (N' := 37) (F := []) (by decide +kernel) (fun hs => ?_) hs
              refine branch (y := 37) (by decide) (fun hs => ?_) (fun hs => ?_) hs
              ·
                exact sound C c_1 [37, 23, 19, 13, 11, 7, 5, 17, 31, 61] [3] 37 hc_1 hs
              ·
                refine stepW C (N' := 43) (F := []) (by decide +kernel) (fun hs => ?_) hs
                refine branch (y := 43) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                ·
                  exact sound C c_2 [43, 23, 19, 13, 11, 7, 5, 17, 31, 61] [37, 3] 43 hc_2 hs
                ·
                  refine stepW C (N' := 85) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                  ·
                    exact sound C c_3 [103, 23, 19, 13, 11, 7, 5, 17, 31, 61] [43, 37, 3] 103 hc_3 hs
                  ·
                    refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      refine stepW C (N' := 151) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 151) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        exact sound C c_4 [151, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [103, 43, 37, 3] 151 hc_4 hs
                      ·
                        refine stepW C (N' := 301) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine stepW C (N' := 367) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 367) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          refine stepW C (N' := 571) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine branch (y := 571) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                          ·
                            exact sound C c_5 [571, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [151, 103, 43, 37, 3] 571 hc_5 hs
                          ·
                            refine stepW C (N' := 607) (F := []) (by decide +kernel) (fun hs => ?_) hs
                            refine branch (y := 607) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                            ·
                              exact sound C c_6 [607, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [571, 151, 103, 43, 37, 3] 607 hc_6 hs
                            ·
                              exact sound C c_7 [367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [607, 571, 151, 103, 43, 37, 3] 607 hc_7 hs
                        ·
                          exact sound C c_8 [127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [367, 151, 103, 43, 37, 3] 367 hc_8 hs
                    ·
                      exact sound C c_9 [23, 19, 13, 11, 7, 5, 17, 31, 61] [127, 103, 43, 37, 3] 127 hc_9 hs
            ·
              refine stepW C (N' := 37) (F := []) (by decide +kernel) (fun hs => ?_) hs
              refine branch (y := 37) (by decide) (fun hs => ?_) (fun hs => ?_) hs
              ·
                refine stepW C (N' := 43) (F := []) (by decide +kernel) (fun hs => ?_) hs
                refine branch (y := 43) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                ·
                  exact sound C c_10 [43, 37, 19, 13, 11, 7, 5, 17, 31, 61] [23, 3] 43 hc_10 hs
                ·
                  refine stepW C (N' := 47) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine branch (y := 47) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                  ·
                    exact sound C c_11 [47, 37, 19, 13, 11, 7, 5, 17, 31, 61] [43, 23, 3] 47 hc_11 hs
                  ·
                    refine stepW C (N' := 73) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 73) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        exact sound C c_12 [103, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [47, 43, 23, 3] 103 hc_12 hs
                      ·
                        refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          refine stepW C (N' := 131) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine branch (y := 131) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                          ·
                            exact sound C c_13 [131, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [103, 47, 43, 23, 3] 131 hc_13 hs
                          ·
                            refine stepW C (N' := 191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                            refine branch (y := 191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                            ·
                              exact sound C c_14 [191, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [131, 103, 47, 43, 23, 3] 191 hc_14 hs
                            ·
                              exact sound C c_15 [127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [191, 131, 103, 47, 43, 23, 3] 191 hc_15 hs
                        ·
                          exact sound C c_16 [73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [127, 103, 47, 43, 23, 3] 127 hc_16 hs
                    ·
                      exact sound C c_17 [37, 19, 13, 11, 7, 5, 17, 31, 61] [73, 47, 43, 23, 3] 73 hc_17 hs
              ·
                refine stepW C (N' := 43) (F := []) (by decide +kernel) (fun hs => ?_) hs
                refine branch (y := 43) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                ·
                  refine stepW C (N' := 47) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine branch (y := 47) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                  ·
                    refine stepW C (N' := 93) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      exact sound C c_18 [103, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [37, 23, 3] 103 hc_18 hs
                    ·
                      refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        refine stepW C (N' := 151) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 151) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          exact sound C c_19 [151, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [103, 37, 23, 3] 151 hc_19 hs
                        ·
                          refine stepW C (N' := 301) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine stepW C (N' := 601) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine stepW C (N' := 607) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine branch (y := 607) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                          ·
                            refine stepW C (N' := 751) (F := []) (by decide +kernel) (fun hs => ?_) hs
                            refine branch (y := 751) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                            ·
                              refine stepW C (N' := 1117) (F := []) (by decide +kernel) (fun hs => ?_) hs
                              refine branch (y := 1117) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                              ·
                                exact sound C c_20 [1117, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [151, 103, 37, 23, 3] 1117 hc_20 hs
                              ·
                                refine stepW C (N' := 1213) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                refine branch (y := 1213) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                ·
                                  exact sound C c_21 [1213, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [1117, 151, 103, 37, 23, 3] 1213 hc_21 hs
                                ·
                                  refine stepW C (N' := 1663) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                  refine branch (y := 1663) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                  ·
                                    refine stepW C (N' := 3325) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine stepW C (N' := 5503) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine branch (y := 5503) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                    ·
                                      exact sound C c_22 [5503, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [1213, 1117, 151, 103, 37, 23, 3] 5503 hc_22 hs
                                    ·
                                      refine stepW C (N' := 6007) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                      refine branch (y := 6007) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                      ·
                                        exact sound C c_23 [6007, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [5503, 1213, 1117, 151, 103, 37, 23, 3] 6007 hc_23 hs
                                      ·
                                        refine stepW C (N' := 8191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                        refine branch (y := 8191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                        ·
                                          refine stepW C (N' := 16381) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                          refine branch (y := 16381) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                          ·
                                            exact sound C c_24 [16381, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [6007, 5503, 1213, 1117, 151, 103, 37, 23, 3] 16381 hc_24 hs
                                          ·
                                            refine stepW C (N' := 19423) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                            refine branch (y := 19423) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                            ·
                                              exact sound C c_25 [19423, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3] 19423 hc_25 hs
                                            ·
                                              refine stepW C (N' := 38845) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                              refine stepW C (N' := 52201) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                              refine branch (y := 52201) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                              ·
                                                exact sound C c_26 [52201, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3] 52201 hc_26 hs
                                              ·
                                                exact sound C c_27 [8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [52201, 19423, 16381, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3] 52201 hc_27 hs
                                        ·
                                          exact sound C c_28 [1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [8191, 6007, 5503, 1213, 1117, 151, 103, 37, 23, 3] 8191 hc_28 hs
                                  ·
                                    exact sound C c_29 [751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [1663, 1213, 1117, 151, 103, 37, 23, 3] 1663 hc_29 hs
                            ·
                              exact sound C c_30 [607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [751, 151, 103, 37, 23, 3] 751 hc_30 hs
                          ·
                            exact sound C c_31 [127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [607, 151, 103, 37, 23, 3] 607 hc_31 hs
                      ·
                        exact sound C c_32 [47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [127, 103, 37, 23, 3] 127 hc_32 hs
                  ·
                    exact sound C c_33 [43, 19, 13, 11, 7, 5, 17, 31, 61] [47, 37, 23, 3] 47 hc_33 hs
                ·
                  exact sound C c_34 [19, 13, 11, 7, 5, 17, 31, 61] [43, 37, 23, 3] 43 hc_34 hs
          ·
            exact sound C c_35 [13, 11, 7, 5, 17, 31, 61] [19, 3] 19 hc_35 hs
        ·
          exact sound C c_36 [11, 7, 5, 17, 31, 61] [13, 3] 13 hc_36 hs
      ·
        exact sound C c_37 [7, 5, 17, 31, 61] [11, 3] 11 hc_37 hs
    ·
      exact sound C c_38 [5, 17, 31, 61] [7, 3] 7 hc_38 hs
  ·
    exact sound C c_39 [17, 31, 61] [5, 3] 5 hc_39 hs

set_option maxHeartbeats 20000000 in
theorem kill_mod16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 257) (hs : St P [11, 31, 43, 61, 257] [3] 3) : False := by
  refine stepW C (N' := 5) (F := []) (by decide +kernel) (fun hs => ?_) hs
  refine branch (y := 5) (by decide) (fun hs => ?_) (fun hs => ?_) hs
  ·
    refine stepW C (N' := 7) (F := []) (by decide +kernel) (fun hs => ?_) hs
    refine branch (y := 7) (by decide) (fun hs => ?_) (fun hs => ?_) hs
    ·
      refine stepW C (N' := 13) (F := []) (by decide +kernel) (fun hs => ?_) hs
      refine branch (y := 13) (by decide) (fun hs => ?_) (fun hs => ?_) hs
      ·
        refine stepW C (N' := 17) (F := []) (by decide +kernel) (fun hs => ?_) hs
        refine branch (y := 17) (by decide) (fun hs => ?_) (fun hs => ?_) hs
        ·
          exact sound C c_40 [17, 13, 7, 5, 11, 31, 43, 61, 257] [3] 17 hc_40 hs
        ·
          refine stepW C (N' := 19) (F := []) (by decide +kernel) (fun hs => ?_) hs
          refine branch (y := 19) (by decide) (fun hs => ?_) (fun hs => ?_) hs
          ·
            refine stepW C (N' := 23) (F := []) (by decide +kernel) (fun hs => ?_) hs
            refine branch (y := 23) (by decide) (fun hs => ?_) (fun hs => ?_) hs
            ·
              refine stepW C (N' := 37) (F := []) (by decide +kernel) (fun hs => ?_) hs
              refine branch (y := 37) (by decide) (fun hs => ?_) (fun hs => ?_) hs
              ·
                refine stepW C (N' := 47) (F := []) (by decide +kernel) (fun hs => ?_) hs
                refine branch (y := 47) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                ·
                  exact sound C c_41 [47, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [17, 3] 47 hc_41 hs
                ·
                  refine stepW C (N' := 73) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine branch (y := 73) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                  ·
                    refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      exact sound C c_42 [103, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [47, 17, 3] 103 hc_42 hs
                    ·
                      refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        exact sound C c_43 [127, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [103, 47, 17, 3] 127 hc_43 hs
                      ·
                        refine stepW C (N' := 137) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 137) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          exact sound C c_44 [137, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [127, 103, 47, 17, 3] 137 hc_44 hs
                        ·
                          refine stepW C (N' := 191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine branch (y := 191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                          ·
                            exact sound C c_45 [191, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [137, 127, 103, 47, 17, 3] 191 hc_45 hs
                          ·
                            refine stepW C (N' := 311) (F := []) (by decide +kernel) (fun hs => ?_) hs
                            refine branch (y := 311) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                            ·
                              exact sound C c_46 [311, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [191, 137, 127, 103, 47, 17, 3] 311 hc_46 hs
                            ·
                              refine stepW C (N' := 367) (F := []) (by decide +kernel) (fun hs => ?_) hs
                              refine branch (y := 367) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                              ·
                                refine stepW C (N' := 383) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                refine branch (y := 383) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                ·
                                  exact sound C c_47 [383, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [311, 191, 137, 127, 103, 47, 17, 3] 383 hc_47 hs
                                ·
                                  refine stepW C (N' := 733) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                  refine branch (y := 733) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                  ·
                                    exact sound C c_48 [733, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [383, 311, 191, 137, 127, 103, 47, 17, 3] 733 hc_48 hs
                                  ·
                                    refine stepW C (N' := 1465) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine stepW C (N' := 1663) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine branch (y := 1663) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                    ·
                                      exact sound C c_49 [1663, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 1663 hc_49 hs
                                    ·
                                      refine stepW C (N' := 3325) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                      refine stepW C (N' := 5693) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                      refine branch (y := 5693) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                      ·
                                        exact sound C c_50 [5693, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 5693 hc_50 hs
                                      ·
                                        refine stepW C (N' := 6143) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                        refine branch (y := 6143) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                        ·
                                          refine stepW C (N' := 7591) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                          refine branch (y := 7591) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                          ·
                                            exact sound C c_51 [7591, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 7591 hc_51 hs
                                          ·
                                            refine stepW C (N' := 8191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                            refine branch (y := 8191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                            ·
                                              refine stepW C (N' := 9343) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                              refine branch (y := 9343) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                              ·
                                                exact sound C c_52 [9343, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 9343 hc_52 hs
                                              ·
                                                refine stepW C (N' := 11743) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                refine branch (y := 11743) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                ·
                                                  exact sound C c_53 [11743, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 11743 hc_53 hs
                                                ·
                                                  refine stepW C (N' := 16381) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                  refine branch (y := 16381) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                  ·
                                                    exact sound C c_54 [16381, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 16381 hc_54 hs
                                                  ·
                                                    refine stepW C (N' := 24571) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                    refine branch (y := 24571) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                    ·
                                                      exact sound C c_55 [24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 24571 hc_55 hs
                                                    ·
                                                      exact sound C c_56 [8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [24571, 16381, 11743, 9343, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 24571 hc_56 hs
                                            ·
                                              exact sound C c_57 [6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [8191, 7591, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 8191 hc_57 hs
                                        ·
                                          exact sound C c_58 [367, 73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [6143, 5693, 1663, 733, 383, 311, 191, 137, 127, 103, 47, 17, 3] 6143 hc_58 hs
                              ·
                                exact sound C c_59 [73, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [367, 311, 191, 137, 127, 103, 47, 17, 3] 367 hc_59 hs
                  ·
                    refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      exact sound C c_60 [103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [73, 47, 17, 3] 103 hc_60 hs
                    ·
                      refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        refine stepW C (N' := 137) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 137) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          exact sound C c_61 [137, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [103, 73, 47, 17, 3] 137 hc_61 hs
                        ·
                          refine stepW C (N' := 191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                          refine branch (y := 191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                          ·
                            exact sound C c_62 [191, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [137, 103, 73, 47, 17, 3] 191 hc_62 hs
                          ·
                            refine stepW C (N' := 311) (F := []) (by decide +kernel) (fun hs => ?_) hs
                            refine branch (y := 311) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                            ·
                              exact sound C c_63 [311, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [191, 137, 103, 73, 47, 17, 3] 311 hc_63 hs
                            ·
                              refine stepW C (N' := 367) (F := []) (by decide +kernel) (fun hs => ?_) hs
                              refine branch (y := 367) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                              ·
                                refine stepW C (N' := 383) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                refine branch (y := 383) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                ·
                                  refine stepW C (N' := 733) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                  refine branch (y := 733) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                  ·
                                    refine stepW C (N' := 1465) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine stepW C (N' := 1531) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                    refine branch (y := 1531) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                    ·
                                      refine stepW C (N' := 1663) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                      refine branch (y := 1663) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                      ·
                                        refine stepW C (N' := 3061) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                        refine branch (y := 3061) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                        ·
                                          refine stepW C (N' := 6121) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                          refine branch (y := 6121) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                          ·
                                            refine stepW C (N' := 8191) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                            refine branch (y := 8191) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                            ·
                                              refine stepW C (N' := 9397) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                              refine branch (y := 9397) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                              ·
                                                refine stepW C (N' := 12241) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                refine branch (y := 12241) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                ·
                                                  refine stepW C (N' := 16381) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                  refine branch (y := 16381) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                  ·
                                                    exact sound C c_64 [16381, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [311, 191, 137, 103, 73, 47, 17, 3] 16381 hc_64 hs
                                                  ·
                                                    refine stepW C (N' := 18793) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                    refine branch (y := 18793) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                    ·
                                                      refine stepW C (N' := 24481) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                      refine branch (y := 24481) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                      ·
                                                        exact sound C c_65 [24481, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [16381, 311, 191, 137, 103, 73, 47, 17, 3] 24481 hc_65 hs
                                                      ·
                                                        refine stepW C (N' := 48961) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                        refine stepW C (N' := 97921) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                        refine stepW C (N' := 97927) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                        refine branch (y := 97927) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                        ·
                                                          exact sound C c_66 [97927, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 97927 hc_66 hs
                                                        ·
                                                          refine stepW C (N' := 131071) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                          refine branch (y := 131071) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                          ·
                                                            refine stepW C (N' := 150343) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                            refine branch (y := 150343) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                            ·
                                                              refine stepW C (N' := 262111) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                              refine branch (y := 262111) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                              ·
                                                                exact sound C c_67 [262111, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 262111 hc_67 hs
                                                              ·
                                                                refine stepW C (N' := 391711) (F := []) (by decide +kernel) (fun hs => ?_) hs
                                                                refine branch (y := 391711) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                                                                ·
                                                                  exact sound C c_68 [391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 391711 hc_68 hs
                                                                ·
                                                                  exact sound C c_69 [150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [391711, 262111, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 391711 hc_69 hs
                                                            ·
                                                              exact sound C c_70 [131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [150343, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 150343 hc_70 hs
                                                          ·
                                                            exact sound C c_71 [18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [131071, 97927, 24481, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 131071 hc_71 hs
                                                    ·
                                                      exact sound C c_72 [12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [18793, 16381, 311, 191, 137, 103, 73, 47, 17, 3] 18793 hc_72 hs
                                                ·
                                                  exact sound C c_73 [9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [12241, 311, 191, 137, 103, 73, 47, 17, 3] 12241 hc_73 hs
                                              ·
                                                exact sound C c_74 [8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [9397, 311, 191, 137, 103, 73, 47, 17, 3] 9397 hc_74 hs
                                            ·
                                              exact sound C c_75 [6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [8191, 311, 191, 137, 103, 73, 47, 17, 3] 8191 hc_75 hs
                                          ·
                                            exact sound C c_76 [3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [6121, 311, 191, 137, 103, 73, 47, 17, 3] 6121 hc_76 hs
                                        ·
                                          exact sound C c_77 [1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [3061, 311, 191, 137, 103, 73, 47, 17, 3] 3061 hc_77 hs
                                      ·
                                        exact sound C c_78 [1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [1663, 311, 191, 137, 103, 73, 47, 17, 3] 1663 hc_78 hs
                                    ·
                                      exact sound C c_79 [733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [1531, 311, 191, 137, 103, 73, 47, 17, 3] 1531 hc_79 hs
                                  ·
                                    exact sound C c_80 [383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [733, 311, 191, 137, 103, 73, 47, 17, 3] 733 hc_80 hs
                                ·
                                  exact sound C c_81 [367, 127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [383, 311, 191, 137, 103, 73, 47, 17, 3] 383 hc_81 hs
                              ·
                                exact sound C c_82 [127, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [367, 311, 191, 137, 103, 73, 47, 17, 3] 367 hc_82 hs
                      ·
                        exact sound C c_83 [37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [127, 103, 73, 47, 17, 3] 127 hc_83 hs
              ·
                refine stepW C (N' := 47) (F := []) (by decide +kernel) (fun hs => ?_) hs
                refine branch (y := 47) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                ·
                  refine stepW C (N' := 93) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine stepW C (N' := 103) (F := []) (by decide +kernel) (fun hs => ?_) hs
                  refine branch (y := 103) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                  ·
                    refine stepW C (N' := 127) (F := []) (by decide +kernel) (fun hs => ?_) hs
                    refine branch (y := 127) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                    ·
                      refine stepW C (N' := 151) (F := []) (by decide +kernel) (fun hs => ?_) hs
                      refine branch (y := 151) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                      ·
                        exact sound C c_84 [151, 127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [37, 17, 3] 151 hc_84 hs
                      ·
                        refine stepW C (N' := 301) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine stepW C (N' := 367) (F := []) (by decide +kernel) (fun hs => ?_) hs
                        refine branch (y := 367) (by decide) (fun hs => ?_) (fun hs => ?_) hs
                        ·
                          exact sound C c_85 [367, 127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [151, 37, 17, 3] 367 hc_85 hs
                        ·
                          exact sound C c_86 [127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [367, 151, 37, 17, 3] 367 hc_86 hs
                    ·
                      exact sound C c_87 [103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [127, 37, 17, 3] 127 hc_87 hs
                  ·
                    exact sound C c_88 [47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [103, 37, 17, 3] 103 hc_88 hs
                ·
                  exact sound C c_89 [23, 19, 13, 7, 5, 11, 31, 43, 61, 257] [47, 37, 17, 3] 47 hc_89 hs
            ·
              exact sound C c_90 [19, 13, 7, 5, 11, 31, 43, 61, 257] [23, 17, 3] 23 hc_90 hs
          ·
            exact sound C c_91 [13, 7, 5, 11, 31, 43, 61, 257] [19, 17, 3] 19 hc_91 hs
      ·
        exact sound C c_92 [7, 5, 11, 31, 43, 61, 257] [13, 3] 13 hc_92 hs
    ·
      exact sound C c_93 [5, 11, 31, 43, 61, 257] [7, 3] 7 hc_93 hs
  ·
    exact sound C c_94 [11, 31, 43, 61, 257] [5, 3] 5 hc_94 hs

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨63, fun n h hiff he _ hm2 hm16 _ _ => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm2 hm16 hm
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 5 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : 3 ^ 5 * 3 = 3 ^ 6 := by norm_num
      rw [e]
      exact hd.mul_left _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have E' : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p := by
    rw [e1, e2] at E
    exact E
  have hcl3 : ∀ p ∈ P, p < 3 → False := fun p hp hp3 => by
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
  have hsplit : m % 4 = 2 ∨ m % 8 = 4 ∨ m % 16 = 8 := by omega
  rcases hsplit with hc4 | hc8 | hc16
  · have hdvd : 5 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 2) hc4
    have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd
    have C : Ctx P m 5 :=
      { hP := hP, E := E'
        s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
        s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
        s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
        hr0 := fun p hp hd => S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd p hp hd
        hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
        led := hled, hm := hm }
    refine kill_mod4 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => (hcl3 p hp hp3).elim⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [List.mem_singleton.mp hy]; exact h3P
  · have hdvd : 17 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 4) hc8
    have h17P : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd
    have C : Ctx P m 17 :=
      { hP := hP, E := E'
        s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
        s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
        s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
        hr0 := fun p hp hd => S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd p hp hd
        hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
        led := hled, hm := hm }
    refine kill_mod8 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => (hcl3 p hp hp3).elim⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [List.mem_singleton.mp hy]; exact h3P
  · have hdvd : 257 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 8) hc16
    have h257P : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd
    have h43P : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
    have h11P : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
    have C : Ctx P m 257 :=
      { hP := hP, E := E'
        s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
        s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
        s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
        hr0 := fun p hp hd => S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hdvd p hp hd
        hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
        led := hled, hm := hm }
    refine kill_mod16 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => (hcl3 p hp hp3).elim⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [List.mem_singleton.mp hy]; exact h3P

end OMA.P_Erdos1052_z3_e5_even

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos1052_z3_e5_even.step_proof
