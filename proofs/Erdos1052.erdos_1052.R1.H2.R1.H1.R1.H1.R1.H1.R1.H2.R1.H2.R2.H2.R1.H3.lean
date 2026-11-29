import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMA.TA_G2H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let prev := subProdsLe N t
    prev ++ (prev.map (fun d => c * d)).filter (fun d => Nat.ble d N)

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))


def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod


def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/

def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

theorem natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b
  · have hlt : b < a := by
      have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
      omega
    exact (Nat.max_eq_left hlt.le).symm
  · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm

def opens (closed X : List ℕ) : List ℕ :=
  X.filter (fun c => !memB c closed && X.all (fun x => (x + 1) % c != 0))

def opensCons (closed : List ℕ) (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if !memB y closed && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

def candsA (p3Max jLim : ℕ) (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range jLim).filter (fun j => (3 ^ j * S) % p3Max != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

def cands (maxV3 maxStepV3 : ℕ) (closed X : List ℕ) (N : ℕ) : List ℕ :=
  candsA (3 ^ maxV3) (min maxV3 maxStepV3) (opens closed X) (succProd X) N

def upOkA (numK denUp Pi S : ℕ) : Bool := Nat.ble (denUp * Pi) (numK * S)

def gapLB (numK denUp Pi S : ℕ) : ℕ :=
  if Nat.ble (denUp * Pi) (numK * S) then 0 else (numK * S) / (denUp * Pi - numK * S) + 1

def rem3Aux (p3 S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Nat.beq ((3 ^ (k + 1) * S) % p3) 0 then rem3Aux p3 S k else k + 1

def ledgerLeftA (p3Max maxV3m1 S : ℕ) : ℕ := rem3Aux p3Max S maxV3m1

def nextMers (M : ℕ) : ℕ :=
  if Nat.ble M 7 then 7 else if Nat.ble M 31 then 31 else if Nat.ble M 127 then 127
  else if Nat.ble M 8191 then 8191 else if Nat.ble M 131071 then 131071
  else if Nat.ble M 524287 then 524287 else M

def openNum (M : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t => (natMax M (2 * c - 1) + 1) * openNum M t

def openDen (M : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t => (natMax M (2 * c - 1) - 1) * openDen M t

def lowOkA (cLo cHi p3Max maxV3m1 : ℕ) (O : List ℕ) (S Pi M : ℕ) : Bool :=
  let ll := ledgerLeftA p3Max maxV3m1 S
  let mm := nextMers M
  Nat.ble 5 M &&
    Nat.blt (cLo * S * openNum M O * (M + 1) ^ ll * (mm + 1))
      (cHi * Pi * openDen M O * (M - 1) ^ ll * (mm - 3))

structure Ctx (P : Finset ℕ) (numK denUp aMin maxV3 maxStepV3 : ℕ) (closed : List ℕ) : Prop where
  hnum : 0 < numK
  hden : 0 < denUp
  hV3 : 1 ≤ maxV3
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  hUp : numK * ∏ p ∈ P, (p + 1) < denUp * ∏ p ∈ P, p
  hLow : 2 ^ aMin * denUp * ∏ p ∈ P, p ≤ (2 ^ aMin + 1) * numK * ∏ p ∈ P, (p + 1)
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hCl : ∀ c ∈ closed, ∀ p ∈ P, ¬ c ∣ p + 1
  led : ¬ 3 ^ maxV3 ∣ ∏ p ∈ P, (p + 1)
  hStep3 : ∀ p ∈ P, ¬ 3 ^ maxStepV3 ∣ p + 1

def St (P : Finset ℕ) (X Y : List ℕ) (M : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < M → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {M y : ℕ} (h : St P X Y M) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y M := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpM => List.mem_cons_of_mem _ (hcl p hp hpM)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl_max {P : Finset ℕ} {X Y : List ℕ} {M y : ℕ}
    (h : St P X Y (max M y)) (hy : y ∉ P) : St P X (y :: Y) (max M (y + 1)) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, fun p hp hlt => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hY x hx
  · by_cases hpe : p = y
    · exact absurd (hpe ▸ hp) hy
    · exact hcl p hp (by omega)

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd; rw [hd]; exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    dsimp only
    rw [List.mem_append]
    by_cases hcd : c ∣ d
    · right
      obtain ⟨k, rfl⟩ := hcd
      have hkt : k ∣ t.prod := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
      have hkN : k ≤ N := (Nat.le_mul_of_pos_left k hc.pos).trans hdN
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, mem_subProdsLe N t ht k hkt hkN, rfl⟩, Nat.ble_eq.mpr hdN⟩
    · left
      have hcop : Nat.Coprime d c := (hc.coprime_iff_not_dvd.mpr hcd).symm
      exact mem_subProdsLe N t ht d (hcop.dvd_of_dvd_mul_left hd) hdN

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)


theorem mem_opens {closed X : List ℕ} {c : ℕ} (hc : c ∈ X) (hcl : c ∉ closed)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens closed X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.all_eq_true]
  refine ⟨?_, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩
  by_contra hb
  rw [Bool.not_eq_false, memB_iff] at hb
  exact hcl hb

theorem opens_cons (closed : List ℕ) (y : ℕ) (X : List ℕ) :
    opens closed (y :: X) = opensCons closed y X (opens closed X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => !memB c closed && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (!memB c closed && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))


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


theorem le_rem3Aux (p3 S : ℕ) : ∀ k r : ℕ, r ≤ k → ¬ p3 ∣ 3 ^ r * S → r ≤ rem3Aux p3 S k
  | 0, r, hr, _ => by omega
  | k + 1, r, hr, hnd => by
    unfold rem3Aux
    split_ifs with h
    · have hne : r ≠ k + 1 := fun he => hnd (he ▸ Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
      exact le_rem3Aux p3 S k r (by omega) hnd
    · omega

theorem mersenne_lt_524287 : ∀ k < 19, (2 ^ k - 1).Prime →
    k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 := by
  intro k hk hp
  have hnot : ∀ d n : ℕ, 1 < d → d < n → d ∣ n → ¬ n.Prime := fun d n h1 h2 hd hpr => by
    rcases hpr.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (hnot 3 15 (by norm_num) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hp (hnot 3 63 (by norm_num) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hp (hnot 3 255 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 7 511 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 3 1023 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 23 2047 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 3 4095 (by norm_num) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hp (hnot 3 16383 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 7 32767 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (hnot 3 65535 (by norm_num) (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact absurd hp (hnot 3 262143 (by norm_num) (by norm_num) (by norm_num))

theorem le_nextMers (M : ℕ) : M ≤ nextMers M := by
  unfold nextMers; simp only [Nat.ble_eq]; split_ifs <;> omega

theorem nextMers_le {q k M : ℕ} (hM5 : 5 ≤ M) (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hM : M ≤ q) :
    nextMers M ≤ q := by
  by_cases h19 : 19 ≤ k
  · have hqbig : 524287 ≤ q := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h19
      norm_num at this; omega
    unfold nextMers; simp only [Nat.ble_eq]; split_ifs <;> omega
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [hqeq] at hq
    rcases mersenne_lt_524287 k (by omega) hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num at hqeq; unfold nextMers; simp only [Nat.ble_eq]; split_ifs <;> omega)

theorem openDen_pos (M : ℕ) (hM5 : 5 ≤ M) : ∀ O : List ℕ, 0 < openDen M O
  | [] => by simp [openDen]
  | c :: t => by
    unfold openDen
    rw [natMax_eq_max]
    have h1 : 0 < max M (2 * c - 1) - 1 := by omega
    exact Nat.mul_pos h1 (openDen_pos M hM5 t)

theorem open_prod_eq (M : ℕ) (hM5 : 5 ≤ M) : ∀ O : List ℕ, O.Nodup →
    ∏ c ∈ O.toFinset, (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) =
      (openNum M O : ℚ) / (openDen M O : ℚ)
  | [], _ => by simp [openNum, openDen]
  | c :: t, hnd => by
    obtain ⟨hct, htn⟩ := List.nodup_cons.mp hnd
    have hne : c ∉ t.toFinset := fun hm => hct (List.mem_toFinset.mp hm)
    rw [List.toFinset_cons, Finset.prod_insert hne, open_prod_eq M hM5 t htn]
    have hNum : openNum M (c :: t) = (max M (2 * c - 1) + 1) * openNum M t := by
      simp only [openNum, natMax_eq_max]
    have hDen : openDen M (c :: t) = (max M (2 * c - 1) - 1) * openDen M t := by
      simp only [openDen, natMax_eq_max]
    rw [hNum, hDen]
    have hm5 : 5 ≤ max M (2 * c - 1) := le_trans hM5 (le_max_left _ _)
    have hsub : ((max M (2 * c - 1) - 1 : ℕ) : ℚ) = ((max M (2 * c - 1) : ℕ) : ℚ) - 1 :=
      Nat.cast_sub (by omega : 1 ≤ max M (2 * c - 1))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    rw [div_mul_div_comm]

theorem cand_mem {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed) {X Y : List ℕ} {N M : ℕ}
    (h : St P X Y M) (hNM : N ≤ M)
    {p : ℕ} (hp : p ∈ P) (hpM : ¬ p < M) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands maxV3 maxStepV3 closed X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2.1
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens closed X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun hcm => C.hCl c hcm p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens closed X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL1 : j < maxV3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : maxV3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hjL2 : j < maxStepV3 := by
    by_contra hj
    exact C.hStep3 p hp ((pow_dvd_pow 3 (by omega : maxStepV3 ≤ j)).trans hjdvd)
  have hjL : j < min maxV3 maxStepV3 := lt_min hjL1 hjL2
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
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens closed X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ maxV3 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc; rw [Bool.not_eq_false, memB_iff] at hc; exact hpX hc
    · by_contra hc; rw [Bool.not_eq_false, memB_iff] at hc; exact hY p hc hp

theorem extend_max {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed) {X Y : List ℕ} {N M N' : ℕ}
    (h : St P X Y M) (hNM : N ≤ M) (hN' : N' < 2 * N)
    (hchk : ∀ v ∈ cands maxV3 maxStepV3 closed X N, dead X Y v = false → M ≤ v → N' ≤ v) :
    St P X Y (max M N') := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpmax => ?_⟩
  by_cases hpM : p < M
  · exact h.2.2.2 p hp hpM
  by_contra hpX
  have hpN' : p < N' := by omega
  obtain ⟨hc, hd⟩ := cand_mem C h hNM hp hpM (by omega) hpX
  have := hchk p hc hd (by omega)
  omega

theorem up_kill {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed) {X Y : List ℕ} {M : ℕ}
    (h : St P X Y M) (hchk : upOkA numK denUp X.prod (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  unfold upOkA at hchk
  rw [Nat.ble_eq] at hchk
  have hsub : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have hprod : ∏ p ∈ P, p = (∏ p ∈ P \ X.toFinset, p) * X.prod := by
    rw [← prod_eq hXn, Finset.prod_sdiff hsub]
  have hsucc : ∏ p ∈ P, (p + 1) = (∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X := by
    rw [← succProd_eq hXn, Finset.prod_sdiff hsub]
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hUp := C.hUp
  rw [hprod, hsucc] at hUp
  have h1 : denUp * ((∏ p ∈ P \ X.toFinset, p) * X.prod) ≤
      numK * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by
    calc denUp * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = (∏ p ∈ P \ X.toFinset, p) * (denUp * X.prod) := by ring
      _ ≤ (∏ p ∈ P \ X.toFinset, (p + 1)) * (numK * succProd X) := Nat.mul_le_mul hQ hchk
      _ = numK * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  omega

theorem gap_jump {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed) {X Y : List ℕ} {M : ℕ}
    (h : St P X Y M) : St P X Y (max M (gapLB numK denUp X.prod (succProd X))) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hlt => ?_⟩
  by_cases hpM : p < M
  · exact hcl p hp hpM
  by_contra hpX
  have hpgap : p < gapLB numK denUp X.prod (succProd X) := by omega
  unfold gapLB at hpgap
  split_ifs at hpgap with hge
  · omega
  · rw [Nat.ble_eq] at hge
    set gap := denUp * X.prod - numK * succProd X
    have hgap_pos : 0 < gap := by omega
    have hp_le : p ≤ (numK * succProd X) / gap := by omega
    have hmul_le : gap * p ≤ numK * succProd X := by
      have := Nat.mul_le_mul_left gap hp_le
      exact this.trans (Nat.mul_div_le (numK * succProd X) gap)
    have hsub : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
    have hpmem : p ∈ P \ X.toFinset := Finset.mem_sdiff.mpr ⟨hp, fun hm => hpX (List.mem_toFinset.mp hm)⟩
    set Q := (P \ X.toFinset).erase p
    have hprodP : ∏ q ∈ P, q = p * (∏ q ∈ Q, q) * X.prod := by
      rw [← prod_eq hXn, ← Finset.prod_sdiff hsub, ← Finset.mul_prod_erase (P \ X.toFinset) (fun q => q) hpmem]
    have hsuccP : ∏ q ∈ P, (q + 1) = (p + 1) * (∏ q ∈ Q, (q + 1)) * succProd X := by
      rw [← succProd_eq hXn, ← Finset.prod_sdiff hsub, ← Finset.mul_prod_erase (P \ X.toFinset) (fun q => q + 1) hpmem]
    have hQpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq =>
      (C.hP q (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1).1.pos
    have hQle : ∏ q ∈ Q, q ≤ ∏ q ∈ Q, (q + 1) := Finset.prod_le_prod' fun q _ => Nat.le_succ q
    have hUp := C.hUp
    rw [hprodP, hsuccP] at hUp
    have hstrict : numK * succProd X * (p + 1) * (∏ q ∈ Q, q) < denUp * X.prod * p * (∏ q ∈ Q, q) := by
      calc numK * succProd X * (p + 1) * (∏ q ∈ Q, q)
          ≤ numK * succProd X * (p + 1) * (∏ q ∈ Q, (q + 1)) := Nat.mul_le_mul_left _ hQle
        _ = numK * ((p + 1) * (∏ q ∈ Q, (q + 1)) * succProd X) := by ring
        _ < denUp * (p * (∏ q ∈ Q, q) * X.prod) := hUp
        _ = denUp * X.prod * p * (∏ q ∈ Q, q) := by ring
    have hlt2 : numK * succProd X * (p + 1) < denUp * X.prod * p :=
      Nat.lt_of_mul_lt_mul_right hstrict
    have hmul_gt : numK * succProd X < gap * p := by
      have : gap * p + numK * succProd X * p = denUp * X.prod * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : numK * succProd X ≤ denUp * X.prod)]
      nlinarith
    omega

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


theorem low_kill {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed) {X Y : List ℕ} {M : ℕ}
    (h : St P X Y M)
    (hchk : lowOkA ((2 ^ aMin + 1) * numK) (2 ^ aMin * denUp) (3 ^ maxV3) (maxV3 - 1)
      (opens closed X) (succProd X) X.prod M = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hM5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQM : ∀ q ∈ P.filter (fun p => p ∉ X), M ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2.1 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens closed X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun hcm => C.hCl _ hcm q hqP (hg q).1) fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hM2 : (2 : ℚ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  have hβM : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQM q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBM1 : (1 : ℚ) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  -- Per-open-prime tight bound on R_A!
  set RA := R.filter (fun q => g q ≠ 1)
  have hginj : Set.InjOn g (RA : Set ℕ) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ RA, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum M (opens closed X) : ℚ) / (openDen M (opens closed X) : ℚ) := by
    have h1 : ∏ q ∈ RA, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ RA, (((max M (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max M (2 * g q - 1) : ℕ) : ℚ) - 1) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2g⟩ := hgp q (hRP q hqR) h1
      exact B_anti (by omega) (max_le (hQM q (hRQ q hqR)) (by omega))
    have h2 : ∏ q ∈ RA, (((max M (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max M (2 * g q - 1) : ℕ) : ℚ) - 1) =
        ∏ c ∈ RA.image g, (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) :=
      (Finset.prod_image (f := fun c => (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1)) hginj).symm
    have hsub_img : RA.image g ⊆ (opens closed X).toFinset := by
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hqR h1)
    have h3 : ∏ c ∈ RA.image g, (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) ≤
        ∏ c ∈ (opens closed X).toFinset, (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) := by
      rw [← Finset.prod_sdiff hsub_img]
      have hpos_img : (0 : ℚ) ≤ ∏ c ∈ RA.image g, (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) :=
        Finset.prod_nonneg fun c _ => by
          have hm5 : (5 : ℚ) ≤ (max M (2 * c - 1) : ℕ) := by exact_mod_cast (le_trans hM5 (le_max_left _ _))
          exact div_nonneg (by linarith) (by linarith)
      have hone_diff : (1 : ℚ) ≤ ∏ c ∈ (opens closed X).toFinset \ RA.image g,
          (((max M (2 * c - 1) : ℕ) : ℚ) + 1) / (((max M (2 * c - 1) : ℕ) : ℚ) - 1) :=
        Finset.one_le_prod fun c _ => by
          have hm5 : (5 : ℚ) ≤ (max M (2 * c - 1) : ℕ) := by exact_mod_cast (le_trans hM5 (le_max_left _ _))
          rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hndO : (opens closed X).Nodup := List.Nodup.filter _ hXn
    exact h1.trans (h2.le.trans (h3.trans (open_prod_eq M hM5 (opens closed X) hndO).le))
  -- 3-adic ledger bound on R_B!
  set RB := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)
  have hledB : ¬ 3 ^ maxV3 ∣ 3 ^ RB.card * succProd X := fun hd => by
    have hsub : ∀ q ∈ RB, q ∈ R := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 := prod_mul_dvd hXP hXn (T := RB) (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ RB.card ∣ ∏ q ∈ RB, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB_lt : RB.card < maxV3 := by
    by_contra hge
    exact hledB ((pow_dvd_pow 3 (by omega : maxV3 ≤ RB.card)).trans (dvd_mul_right _ _))
  have hcardB : RB.card ≤ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) :=
    le_rem3Aux (3 ^ maxV3) (succProd X) (maxV3 - 1) RB.card (by have := C.hV3; omega) hledB
  have hprodB : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) := by
    have h1 : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ RB.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβM q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    exact h1.trans (pow_le_pow_right₀ hBM1 hcardB)
  -- Mersenne tail bound with nextMers M!
  set RC := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1)
  have hpow : ∀ q ∈ RC, ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  have hMle_mm : M ≤ nextMers M := le_nextMers M
  have hprodC : ∏ q ∈ RC, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((nextMers M : ℚ) + 1) / ((nextMers M : ℚ) - 3) := by
    refine tail_bound _ _ (nextMers M) rfl (by omega)
      (fun q hq => by
        obtain ⟨k, hk⟩ := hpow q hq
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact nextMers_le hM5 (C.hP q (hRP q hqR)).1 hk (hQM q (hRQ q hqR)))
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hpow q hq
        obtain ⟨k', hk'⟩ := hpow q' hq'
        have hkk : k < k' := by
          by_contra hge
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge); omega
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
        rw [pow_succ] at this; omega)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum M (opens closed X) : ℚ) / (openDen M (opens closed X) : ℚ)) *
      (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) *
      (((nextMers M : ℚ) + 1) / ((nextMers M : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hnonnegA : (0 : ℚ) ≤ (openNum M (opens closed X) : ℚ) / (openDen M (opens closed X) : ℚ) := by positivity
    have hnonnegB : (0 : ℚ) ≤ (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) :=
      pow_nonneg (by linarith) _
    refine mul_le_mul (mul_le_mul hprodA hprodB
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hnonnegA)
      hprodC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (mul_nonneg hnonnegA hnonnegB)
  -- Combine with C.hLow in ℚ!
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (C.hP p hp).1.pos
  have hprod_rat : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (C.hP p hp).1.pos
    field_simp
  have hLowQ : ((2 : ℚ) ^ aMin) * (denUp : ℚ) ≤
      ((2 : ℚ) ^ aMin + 1) * (numK : ℚ) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    have hcast := (Nat.cast_le (α := ℚ)).mpr C.hLow
    push_cast at hcast
    rw [hprod_rat, mul_div_assoc', le_div_iff₀ hPpos]
    linarith
  have hQle := hpath.trans hRbound
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := by positivity
  have hcoeff_nn : (0 : ℚ) ≤ ((2 : ℚ) ^ aMin + 1) * (numK : ℚ) := by positivity
  have hbound : ((2 : ℚ) ^ aMin) * (denUp : ℚ) ≤
      ((2 : ℚ) ^ aMin + 1) * (numK : ℚ) *
      (((succProd X : ℚ) / (X.prod : ℚ)) *
        (((openNum M (opens closed X) : ℚ) / (openDen M (opens closed X) : ℚ)) *
         (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) *
         (((nextMers M : ℚ) + 1) / ((nextMers M : ℚ) - 3)))) := by
    refine hLowQ.trans ?_
    rw [← hsplitP]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQle hSq) hcoeff_nn
  -- Strict inequality from hnum!
  have hPipos : (0 : ℚ) < (X.prod : ℚ) := by exact_mod_cast List.prod_pos hXpos
  have hoDpos : (0 : ℚ) < (openDen M (opens closed X) : ℚ) := by
    exact_mod_cast openDen_pos M hM5 (opens closed X)
  have hM1pos : (0 : ℚ) < (M : ℚ) - 1 := by
    have : (5 : ℚ) ≤ M := by exact_mod_cast hM5
    linarith
  have hmm3pos : (0 : ℚ) < (nextMers M : ℚ) - 3 := by
    have : (5 : ℚ) ≤ nextMers M := by exact_mod_cast (le_trans hM5 hMle_mm)
    linarith
  have hnumQ : (((2 : ℚ) ^ aMin + 1) * (numK : ℚ) * (succProd X : ℚ) * (openNum M (opens closed X) : ℚ) *
      ((M : ℚ) + 1) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) * ((nextMers M : ℚ) + 1)) <
      ((2 : ℚ) ^ aMin * (denUp : ℚ) * (X.prod : ℚ) * (openDen M (opens closed X) : ℚ) *
      ((M : ℚ) - 1) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) * ((nextMers M : ℚ) - 3)) := by
    have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
    have hs1 : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := Nat.cast_sub (by omega)
    have hs3 : ((nextMers M - 3 : ℕ) : ℚ) = (nextMers M : ℚ) - 3 := Nat.cast_sub (by omega)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hs1, hs3] at hq
    exact hq
  have hstrict : ((2 : ℚ) ^ aMin + 1) * (numK : ℚ) *
      (((succProd X : ℚ) / (X.prod : ℚ)) *
        (((openNum M (opens closed X) : ℚ) / (openDen M (opens closed X) : ℚ)) *
         (((M : ℚ) + 1) / ((M : ℚ) - 1)) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) *
         (((nextMers M : ℚ) + 1) / ((nextMers M : ℚ) - 3)))) <
      ((2 : ℚ) ^ aMin) * (denUp : ℚ) := by
    rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    calc _ = ((2 : ℚ) ^ aMin + 1) * (numK : ℚ) * (succProd X : ℚ) * (openNum M (opens closed X) : ℚ) *
              ((M : ℚ) + 1) ^ ledgerLeftA (3 ^ maxV3) (maxV3 - 1) (succProd X) * ((nextMers M : ℚ) + 1) := by ring
      _ < _ := hnumQ
      _ = _ := by ring
  linarith

def search (numK denUp cLo cHi p3Max maxV3m1 jLim : ℕ) (closed : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, M, O, S, Pi, l =>
    upOkA numK denUp Pi S ||
    lowOkA cLo cHi p3Max maxV3m1 O S Pi M ||
    holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == M) ||
    match firstLive X Y (l.length + 1) l with
    | none =>
      let N2 := 2 * N - 1
      let M2 := natMax M N2
      search numK denUp cLo cHi p3Max maxV3m1 jLim closed holes f X Y N2 M2 O S Pi
        (candsA p3Max jLim O S N2)
    | some (y, r) =>
      let O1 := opensCons closed y X O
      let S1 := (y + 1) * S
      let Pi1 := y * Pi
      let N1 := natMax (natMax M y) (gapLB numK denUp Pi1 S1)
      (upOkA numK denUp Pi1 S1 ||
       lowOkA cLo cHi p3Max maxV3m1 O1 S1 Pi1 N1 ||
       search numK denUp cLo cHi p3Max maxV3m1 jLim closed holes f (y :: X) Y N1 N1 O1 S1 Pi1
         (candsA p3Max jLim O1 S1 N1)) &&
      search numK denUp cLo cHi p3Max maxV3m1 jLim closed holes f X (y :: Y) N (natMax M (y + 1)) O S Pi r

theorem sound {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y M, (X, Y, M) ∈ holes → St P X Y M → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N M : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens closed X → S = succProd X → Pi = X.prod → 1 ≤ N → N ≤ M →
      (∀ v ∈ cands maxV3 maxStepV3 closed X N, dead X Y v = false → M ≤ v → v ∈ l) →
      (∀ v ∈ l, v ∈ cands maxV3 maxStepV3 closed X N) →
      search numK denUp ((2 ^ aMin + 1) * numK) (2 ^ aMin * denUp) (3 ^ maxV3) (maxV3 - 1) (min maxV3 maxStepV3)
        closed holes f X Y N M O S Pi l = true →
      St P X Y M → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, M, O, S, Pi, l, hO, hS, hPi, hN1, hNM, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hm⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        dsimp only at h
        rw [natMax_eq_max] at h
        refine sound C holes hh f X Y (2 * N - 1) (max M (2 * N - 1)) _ _ _ _
          rfl rfl rfl (by omega) (le_max_right _ _)
          (fun v hv _ _ => hv) (fun v hv => hv) h
          (extend_max C hs hNM (by omega) fun v hv hd hvM => ?_)
        rw [hall v (hI v hv hd hvM)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        dsimp only at h
        rw [natMax_eq_max, natMax_eq_max, natMax_eq_max, Bool.and_eq_true] at h
        have hs' : St P X Y (max M y) :=
          extend_max C hs hNM (by omega) fun v hv hd hvM => hymin v (hI v hv hd hvM) hd
        by_cases hy : y ∈ P
        · have hs1 : St P (y :: X) Y (max (max M y) (gapLB numK denUp (y * X.prod) ((y + 1) * succProd X))) :=
            gap_jump C (incl hs' hy hyX)
          have hbranch := h.1
          rw [Bool.or_eq_true, Bool.or_eq_true] at hbranch
          rcases hbranch with (hup | hlo) | hrec
          · exact up_kill C hs1 hup
          · rw [← opens_cons] at hlo
            exact low_kill C hs1 hlo
          · have hl : candsA (3 ^ maxV3) (min maxV3 maxStepV3) (opensCons closed y X (opens closed X)) ((y + 1) * succProd X)
                (max (max M y) (gapLB numK denUp (y * X.prod) ((y + 1) * succProd X))) =
                cands maxV3 maxStepV3 closed (y :: X)
                (max (max M y) (gapLB numK denUp (y * X.prod) ((y + 1) * succProd X))) := by
              unfold cands; rw [opens_cons]; rfl
            exact sound C holes hh f (y :: X) Y _ _ _ _ _ _ (opens_cons closed y X).symm rfl rfl
              (by omega) le_rfl (fun v hv _ _ => hl ▸ hv) (fun v hv => hl ▸ hv) hrec hs1
        · exact sound C holes hh f X (y :: Y) N (max M (y + 1)) _ _ _ _ rfl rfl rfl
            hN1 (hNM.trans (le_max_left _ _))
            (fun v hv hd hvM => hrest v (hI v hv (dead_cons hd).1 (by omega)) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl_max hs' hy)

theorem chunk_sound {P : Finset ℕ} {numK denUp aMin maxV3 maxStepV3 cLo cHi p3Max maxV3m1 jLim : ℕ} {closed : List ℕ}
    (C : Ctx P numK denUp aMin maxV3 maxStepV3 closed)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y M, (X, Y, M) ∈ holes → St P X Y M → False)
    (hcLo : cLo = (2 ^ aMin + 1) * numK) (hcHi : cHi = 2 ^ aMin * denUp)
    (hp3 : p3Max = 3 ^ maxV3) (hm1 : maxV3m1 = maxV3 - 1) (hjL : jLim = min maxV3 maxStepV3)
    (f : ℕ) (X Y : List ℕ) (M : ℕ) (hM : 1 ≤ M)
    (h : search numK denUp cLo cHi p3Max maxV3m1 jLim closed holes f X Y M M
      (opens closed X) (succProd X) X.prod (candsA p3Max jLim (opens closed X) (succProd X) M) = true) :
    St P X Y M → False := by
  subst hcLo hcHi hp3 hm1 hjL
  exact sound C holes hh f X Y M M _ _ _ _ rfl rfl rfl hM le_rfl (fun v hv _ _ => hv) (fun v hv => hv) h

theorem ctx_of_eq {P : Finset ℕ} {a K' K aMin maxV3 maxStepV3 : ℕ} {closed : List ℕ}
    (hK' : 0 < K') (hK : 0 < K) (hV3 : 1 ≤ maxV3)
    (ha : aMin ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hK3 : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3} : Finset ℕ))
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p)
    (hCl : ∀ c ∈ closed, ∀ p ∈ P, ¬ c ∣ p + 1)
    (led : ¬ 3 ^ maxV3 ∣ ∏ p ∈ P, (p + 1))
    (hStep3 : ∀ p ∈ P, ¬ 3 ^ maxStepV3 ∣ p + 1) :
    Ctx P K' (2 * K) aMin maxV3 maxStepV3 closed := by
  have hP2 : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP2 hK3 E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hprod_pos : 0 < ∏ p ∈ P, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hUp : K' * ∏ p ∈ P, (p + 1) < (2 * K) * ∏ p ∈ P, p := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h1 : 2 ^ a * (K' * ∏ p ∈ P, (p + 1)) < 2 ^ a * ((2 * K) * ∏ p ∈ P, p) := by
      calc 2 ^ a * (K' * ∏ p ∈ P, (p + 1))
          < (2 ^ a + 1) * (K' * ∏ p ∈ P, (p + 1)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' hprod_pos)
        _ = (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
        _ = 2 ^ (a + 1) * K * ∏ p ∈ P, p := E
        _ = 2 ^ a * ((2 * K) * ∏ p ∈ P, p) := by rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hLow : 2 ^ aMin * (2 * K) * ∏ p ∈ P, p ≤ (2 ^ aMin + 1) * K' * ∏ p ∈ P, (p + 1) := by
    have h2le : 2 ^ aMin ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h2pos : 0 < 2 ^ a := by positivity
    have h1 : 2 ^ a * (2 ^ aMin * (2 * K) * ∏ p ∈ P, p) ≤ 2 ^ a * ((2 ^ aMin + 1) * K' * ∏ p ∈ P, (p + 1)) := by
      calc 2 ^ a * (2 ^ aMin * (2 * K) * ∏ p ∈ P, p)
          = 2 ^ aMin * (2 ^ (a + 1) * K * ∏ p ∈ P, p) := by rw [pow_succ]; ring
        _ = 2 ^ aMin * ((2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1)) := by rw [← E]
        _ = (2 ^ aMin * 2 ^ a + 2 ^ aMin) * (K' * ∏ p ∈ P, (p + 1)) := by ring
        _ ≤ (2 ^ aMin * 2 ^ a + 2 ^ a) * (K' * ∏ p ∈ P, (p + 1)) := Nat.mul_le_mul_right _ (Nat.add_le_add_left h2le _)
        _ = 2 ^ a * ((2 ^ aMin + 1) * K' * ∏ p ∈ P, (p + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 h2pos
  exact ⟨hK', by omega, hV3, hP, hUp, hLow,
    fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
    fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
    fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
    hCl, led, hStep3⟩

theorem not_pow3_dvd_of_eq {P : Finset ℕ} {a K' e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ¬ 3 ^ (e + 1) ∣ ∏ p ∈ P, (p + 1) := by
  intro hd
  have h1 : 3 ^ (e + 1) ∣ 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    exact hd.mul_left _
  have h2 : 3 ^ e * 3 ∣ 3 ^ e * (2 ^ (a + 1) * ∏ p ∈ P, p) := by
    rw [← pow_succ]
    convert h1 using 1
    ring
  have h3 : 3 ∣ 2 ^ (a + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h2pow | hprod
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp (Nat.prime_three.dvd_of_dvd_pow h2pow)
    norm_num at this
  · obtain ⟨p, hp, hpd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p => p)).mp hprod
    exact (hP p hp).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd).symm

end OMA.TA_G2H3


namespace OMA.TA_G2H3.Run

private def ch_cLo : ℕ := 16214597840079861477553492172736585112509102492698979463573324403796091369739520140
private def ch_cHi : ℕ := 32414374292737346482092767259392058172812986427360756934949598236839169858885124096
private lemma ch_hcLo : ch_cLo = (2 ^ 262 + 1) * 2188 := by decide +kernel
private lemma ch_hcHi : ch_cHi = 2 ^ 262 * 4374 := by decide +kernel
def ch_x0 : List ℕ := [63963007, 1048573, 524287, 499711, 2143, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y0 : List ℕ := [33777151, 228223, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c0 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    25 ch_x0 ch_y0 63963007 63963007 (OMA.TA_G2H3.opens [257, 547] ch_x0) (OMA.TA_G2H3.succProd ch_x0) ch_x0.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x0) (OMA.TA_G2H3.succProd ch_x0) 63963007) = true := by
  decide +kernel
theorem ch_d0 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x0 ch_y0 63963007 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x0 ch_y0 63963007 (by norm_num) ch_c0

def ch_x1 : List ℕ := [2143, 1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y1 : List ℕ := [3, 13]
set_option maxHeartbeats 0 in
theorem ch_c1 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x0, ch_y0, 63963007)]
    26 ch_x1 ch_y1 204306 204306 (OMA.TA_G2H3.opens [257, 547] ch_x1) (OMA.TA_G2H3.succProd ch_x1) ch_x1.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x1) (OMA.TA_G2H3.succProd ch_x1) 204306) = true := by
  decide +kernel
theorem ch_d1 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x1 ch_y1 204306 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x0, ch_y0, 63963007)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d0 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x1 ch_y1 204306 (by norm_num) ch_c1

def ch_x2 : List ℕ := [1783, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y2 : List ℕ := [3, 13]
set_option maxHeartbeats 0 in
theorem ch_c2 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x1, ch_y1, 204306)]
    28 ch_x2 ch_y2 2121 2121 (OMA.TA_G2H3.opens [257, 547] ch_x2) (OMA.TA_G2H3.succProd ch_x2) ch_x2.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x2) (OMA.TA_G2H3.succProd ch_x2) 2121) = true := by
  decide +kernel
theorem ch_d2 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x2 ch_y2 2121 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x1, ch_y1, 204306)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d1 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x2 ch_y2 2121 (by norm_num) ch_c2

def ch_x3 : List ℕ := [131071, 75181, 37591, 2143, 1951, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y3 : List ℕ := [1783, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c3 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    25 ch_x3 ch_y3 177581 177581 (OMA.TA_G2H3.opens [257, 547] ch_x3) (OMA.TA_G2H3.succProd ch_x3) ch_x3.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x3) (OMA.TA_G2H3.succProd ch_x3) 177581) = true := by
  decide +kernel
theorem ch_d3 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x3 ch_y3 177581 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x3 ch_y3 177581 (by norm_num) ch_c3

def ch_x4 : List ℕ := [1951, 223, 127, 67, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y4 : List ℕ := [1783, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c4 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x3, ch_y3, 177581)]
    26 ch_x4 ch_y4 1951 1951 (OMA.TA_G2H3.opens [257, 547] ch_x4) (OMA.TA_G2H3.succProd ch_x4) ch_x4.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x4) (OMA.TA_G2H3.succProd ch_x4) 1951) = true := by
  decide +kernel
theorem ch_d4 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x4 ch_y4 1951 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x3, ch_y3, 177581)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d3 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x4 ch_y4 1951 (by norm_num) ch_c4

def ch_x5 : List ℕ := [2096893, 1994623, 1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y5 : List ℕ := [1925827, 1114111, 1048573, 556987, 552703, 262111, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c5 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x5 ch_y5 5555627 5555627 (OMA.TA_G2H3.opens [257, 547] ch_x5) (OMA.TA_G2H3.succProd ch_x5) ch_x5.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x5) (OMA.TA_G2H3.succProd ch_x5) 5555627) = true := by
  decide +kernel
theorem ch_d5 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x5 ch_y5 5555627 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x5 ch_y5 5555627 (by norm_num) ch_c5

def ch_x6 : List ℕ := [1048447, 524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y6 : List ℕ := [556987, 552703, 262111, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c6 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x5, ch_y5, 5555627)]
    27 ch_x6 ch_y6 1048447 1048447 (OMA.TA_G2H3.opens [257, 547] ch_x6) (OMA.TA_G2H3.succProd ch_x6) ch_x6.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x6) (OMA.TA_G2H3.succProd ch_x6) 1048447) = true := by
  decide +kernel
theorem ch_d6 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x6 ch_y6 1048447 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x5, ch_y5, 5555627)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d5 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x6 ch_y6 1048447 (by norm_num) ch_c6

def ch_x7 : List ℕ := [524287, 15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y7 : List ℕ := [262111, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c7 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x6, ch_y6, 1048447)]
    30 ch_x7 ch_y7 524287 524287 (OMA.TA_G2H3.opens [257, 547] ch_x7) (OMA.TA_G2H3.succProd ch_x7) ch_x7.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x7) (OMA.TA_G2H3.succProd ch_x7) 524287) = true := by
  decide +kernel
theorem ch_d7 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x7 ch_y7 524287 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x6, ch_y6, 1048447)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d6 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 30 ch_x7 ch_y7 524287 (by norm_num) ch_c7

def ch_x8 : List ℕ := [15583, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y8 : List ℕ := [67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c8 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x7, ch_y7, 524287)]
    29 ch_x8 ch_y8 248794 248794 (OMA.TA_G2H3.opens [257, 547] ch_x8) (OMA.TA_G2H3.succProd ch_x8) ch_x8.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x8) (OMA.TA_G2H3.succProd ch_x8) 248794) = true := by
  decide +kernel
theorem ch_d8 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x8 ch_y8 248794 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x7, ch_y7, 524287)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d7 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 29 ch_x8 ch_y8 248794 (by norm_num) ch_c8

def ch_x9 : List ℕ := [284407, 16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y9 : List ℕ := [217201, 149503, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c9 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x9 ch_y9 284407 284407 (OMA.TA_G2H3.opens [257, 547] ch_x9) (OMA.TA_G2H3.succProd ch_x9) ch_x9.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x9) (OMA.TA_G2H3.succProd ch_x9) 284407) = true := by
  decide +kernel
theorem ch_d9 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x9 ch_y9 284407 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x9 ch_y9 284407 (by norm_num) ch_c9

def ch_x10 : List ℕ := [16381, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y10 : List ℕ := [15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c10 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x9, ch_y9, 284407)]
    26 ch_x10 ch_y10 139951 139951 (OMA.TA_G2H3.opens [257, 547] ch_x10) (OMA.TA_G2H3.succProd ch_x10) ch_x10.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x10) (OMA.TA_G2H3.succProd ch_x10) 139951) = true := by
  decide +kernel
theorem ch_d10 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x10 ch_y10 139951 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x9, ch_y9, 284407)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d9 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x10 ch_y10 139951 (by norm_num) ch_c10

def ch_x11 : List ℕ := [67108351, 35647231, 16777183, 524287, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y11 : List ℕ := [17825791, 9492991, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c11 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    27 ch_x11 ch_y11 74637442 74637442 (OMA.TA_G2H3.opens [257, 547] ch_x11) (OMA.TA_G2H3.succProd ch_x11) ch_x11.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x11) (OMA.TA_G2H3.succProd ch_x11) 74637442) = true := by
  decide +kernel
theorem ch_d11 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x11 ch_y11 74637442 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x11 ch_y11 74637442 (by norm_num) ch_c11

def ch_x12 : List ℕ := [524287, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y12 : List ℕ := [16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c12 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x11, ch_y11, 74637442)]
    28 ch_x12 ch_y12 8623901 8623901 (OMA.TA_G2H3.opens [257, 547] ch_x12) (OMA.TA_G2H3.succProd ch_x12) ch_x12.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x12) (OMA.TA_G2H3.succProd ch_x12) 8623901) = true := by
  decide +kernel
theorem ch_d12 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x12 ch_y12 8623901 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x11, ch_y11, 74637442)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d11 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x12 ch_y12 8623901 (by norm_num) ch_c12

def ch_x13 : List ℕ := [1048447, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y13 : List ℕ := [556987, 524287, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c13 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    28 ch_x13 ch_y13 1048447 1048447 (OMA.TA_G2H3.opens [257, 547] ch_x13) (OMA.TA_G2H3.succProd ch_x13) ch_x13.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x13) (OMA.TA_G2H3.succProd ch_x13) 1048447) = true := by
  decide +kernel
theorem ch_d13 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x13 ch_y13 1048447 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x13 ch_y13 1048447 (by norm_num) ch_c13

def ch_x14 : List ℕ := [1114111, 217201, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y14 : List ℕ := [1048447, 556987, 524287, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c14 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    23 ch_x14 ch_y14 1114111 1114111 (OMA.TA_G2H3.opens [257, 547] ch_x14) (OMA.TA_G2H3.succProd ch_x14) ch_x14.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x14) (OMA.TA_G2H3.succProd ch_x14) 1114111) = true := by
  decide +kernel
theorem ch_d14 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x14 ch_y14 1114111 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 23 ch_x14 ch_y14 1114111 (by norm_num) ch_c14

def ch_x15 : List ℕ := [33554167, 4746493, 4194271, 2373247, 524221, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y15 : List ℕ := [1114111, 217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c15 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    25 ch_x15 ch_y15 232677404 232677404 (OMA.TA_G2H3.opens [257, 547] ch_x15) (OMA.TA_G2H3.succProd ch_x15) ch_x15.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x15) (OMA.TA_G2H3.succProd ch_x15) 232677404) = true := by
  decide +kernel
theorem ch_d15 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x15 ch_y15 232677404 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x15 ch_y15 232677404 (by norm_num) ch_c15

def ch_x16 : List ℕ := [524221, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y16 : List ℕ := [217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c16 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x15, ch_y15, 232677404)]
    26 ch_x16 ch_y16 1105502 1105502 (OMA.TA_G2H3.opens [257, 547] ch_x16) (OMA.TA_G2H3.succProd ch_x16) ch_x16.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x16) (OMA.TA_G2H3.succProd ch_x16) 1105502) = true := by
  decide +kernel
theorem ch_d16 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x16 ch_y16 1105502 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x15, ch_y15, 232677404)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d15 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x16 ch_y16 1105502 (by norm_num) ch_c16

def ch_x17 : List ℕ := [4746493, 4194271, 2373247, 524287, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y17 : List ℕ := [1114111, 524221, 217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c17 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x17 ch_y17 29120143 29120143 (OMA.TA_G2H3.opens [257, 547] ch_x17) (OMA.TA_G2H3.succProd ch_x17) ch_x17.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x17) (OMA.TA_G2H3.succProd ch_x17) 29120143) = true := by
  decide +kernel
theorem ch_d17 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x17 ch_y17 29120143 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x17 ch_y17 29120143 (by norm_num) ch_c17

def ch_x18 : List ℕ := [524287, 262111, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y18 : List ℕ := [524221, 217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c18 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x17, ch_y17, 29120143)]
    26 ch_x18 ch_y18 1105209 1105209 (OMA.TA_G2H3.opens [257, 547] ch_x18) (OMA.TA_G2H3.succProd ch_x18) ch_x18.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x18) (OMA.TA_G2H3.succProd ch_x18) 1105209) = true := by
  decide +kernel
theorem ch_d18 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x18 ch_y18 1105209 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x17, ch_y17, 29120143)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d17 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x18 ch_y18 1105209 (by norm_num) ch_c18

def ch_x19 : List ℕ := [1114111, 1048573, 1048447, 524287, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y19 : List ℕ := [556987, 262111, 217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c19 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x19 ch_y19 1114111 1114111 (OMA.TA_G2H3.opens [257, 547] ch_x19) (OMA.TA_G2H3.succProd ch_x19) ch_x19.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x19) (OMA.TA_G2H3.succProd ch_x19) 1114111) = true := by
  decide +kernel
theorem ch_d19 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x19 ch_y19 1114111 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x19 ch_y19 1114111 (by norm_num) ch_c19

def ch_x20 : List ℕ := [524287, 131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y20 : List ℕ := [262111, 217201, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c20 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x19, ch_y19, 1114111)]
    24 ch_x20 ch_y20 524287 524287 (OMA.TA_G2H3.opens [257, 547] ch_x20) (OMA.TA_G2H3.succProd ch_x20) ch_x20.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x20) (OMA.TA_G2H3.succProd ch_x20) 524287) = true := by
  decide +kernel
theorem ch_d20 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x20 ch_y20 524287 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x19, ch_y19, 1114111)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d19 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x20 ch_y20 524287 (by norm_num) ch_c20

def ch_x21 : List ℕ := [131071, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y21 : List ℕ := [16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c21 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x12, ch_y12, 8623901), (ch_x13, ch_y13, 1048447), (ch_x14, ch_y14, 1114111), (ch_x16, ch_y16, 1105502), (ch_x18, ch_y18, 1105209), (ch_x20, ch_y20, 524287)]
    27 ch_x21 ch_y21 150890 150890 (OMA.TA_G2H3.opens [257, 547] ch_x21) (OMA.TA_G2H3.succProd ch_x21) ch_x21.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x21) (OMA.TA_G2H3.succProd ch_x21) 150890) = true := by
  decide +kernel
theorem ch_d21 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x21 ch_y21 150890 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x12, ch_y12, 8623901), (ch_x13, ch_y13, 1048447), (ch_x14, ch_y14, 1114111), (ch_x16, ch_y16, 1105502), (ch_x18, ch_y18, 1105209), (ch_x20, ch_y20, 524287)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d12 C
    · exact ch_d13 C
    · exact ch_d14 C
    · exact ch_d16 C
    · exact ch_d18 C
    · exact ch_d20 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x21 ch_y21 150890 (by norm_num) ch_c21

def ch_x22 : List ℕ := [524287, 524221, 262111, 217201, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y22 : List ℕ := [131071, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c22 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x22 ch_y22 524287 524287 (OMA.TA_G2H3.opens [257, 547] ch_x22) (OMA.TA_G2H3.succProd ch_x22) ch_x22.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x22) (OMA.TA_G2H3.succProd ch_x22) 524287) = true := by
  decide +kernel
theorem ch_d22 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x22 ch_y22 524287 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x22 ch_y22 524287 (by norm_num) ch_c22

def ch_x23 : List ℕ := [217201, 18541, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y23 : List ℕ := [131071, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c23 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x22, ch_y22, 524287)]
    27 ch_x23 ch_y23 217201 217201 (OMA.TA_G2H3.opens [257, 547] ch_x23) (OMA.TA_G2H3.succProd ch_x23) ch_x23.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x23) (OMA.TA_G2H3.succProd ch_x23) 217201) = true := by
  decide +kernel
theorem ch_d23 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x23 ch_y23 217201 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x22, ch_y22, 524287)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d22 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x23 ch_y23 217201 (by norm_num) ch_c23

def ch_x24 : List ℕ := [131071, 34543, 8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y24 : List ℕ := [18541, 16381, 15583, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c24 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    21 ch_x24 ch_y24 131071 131071 (OMA.TA_G2H3.opens [257, 547] ch_x24) (OMA.TA_G2H3.succProd ch_x24) ch_x24.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x24) (OMA.TA_G2H3.succProd ch_x24) 131071) = true := by
  decide +kernel
theorem ch_d24 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x24 ch_y24 131071 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 21 ch_x24 ch_y24 131071 (by norm_num) ch_c24

def ch_x25 : List ℕ := [8191, 487, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y25 : List ℕ := [67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c25 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x8, ch_y8, 248794), (ch_x10, ch_y10, 139951), (ch_x21, ch_y21, 150890), (ch_x23, ch_y23, 217201), (ch_x24, ch_y24, 131071)]
    28 ch_x25 ch_y25 14665 14665 (OMA.TA_G2H3.opens [257, 547] ch_x25) (OMA.TA_G2H3.succProd ch_x25) ch_x25.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x25) (OMA.TA_G2H3.succProd ch_x25) 14665) = true := by
  decide +kernel
theorem ch_d25 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x25 ch_y25 14665 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x8, ch_y8, 248794), (ch_x10, ch_y10, 139951), (ch_x21, ch_y21, 150890), (ch_x23, ch_y23, 217201), (ch_x24, ch_y24, 131071)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d8 C
    · exact ch_d10 C
    · exact ch_d21 C
    · exact ch_d23 C
    · exact ch_d24 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x25 ch_y25 14665 (by norm_num) ch_c25

def ch_x26 : List ℕ := [17670271, 16777183, 4194271, 2096893, 1048447, 524287, 249727, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y26 : List ℕ := [487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c26 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x26 ch_y26 17670271 17670271 (OMA.TA_G2H3.opens [257, 547] ch_x26) (OMA.TA_G2H3.succProd ch_x26) ch_x26.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x26) (OMA.TA_G2H3.succProd ch_x26) 17670271) = true := by
  decide +kernel
theorem ch_d26 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x26 ch_y26 17670271 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x26 ch_y26 17670271 (by norm_num) ch_c26

def ch_x27 : List ℕ := [524287, 249727, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y27 : List ℕ := [487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c27 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x26, ch_y26, 17670271)]
    25 ch_x27 ch_y27 537177 537177 (OMA.TA_G2H3.opens [257, 547] ch_x27) (OMA.TA_G2H3.succProd ch_x27) ch_x27.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x27) (OMA.TA_G2H3.succProd ch_x27) 537177) = true := by
  decide +kernel
theorem ch_d27 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x27 ch_y27 537177 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x26, ch_y26, 17670271)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d26 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x27 ch_y27 537177 (by norm_num) ch_c27

def ch_x28 : List ℕ := [17670271, 16777183, 524287, 524221, 262111, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y28 : List ℕ := [7928863, 249727, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c28 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x28 ch_y28 37047774 37047774 (OMA.TA_G2H3.opens [257, 547] ch_x28) (OMA.TA_G2H3.succProd ch_x28) ch_x28.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x28) (OMA.TA_G2H3.succProd ch_x28) 37047774) = true := by
  decide +kernel
theorem ch_d28 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x28 ch_y28 37047774 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x28 ch_y28 37047774 (by norm_num) ch_c28

def ch_x29 : List ℕ := [524287, 524221, 262111, 228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y29 : List ℕ := [249727, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c29 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x28, ch_y28, 37047774)]
    27 ch_x29 ch_y29 6983769 6983769 (OMA.TA_G2H3.opens [257, 547] ch_x29) (OMA.TA_G2H3.succProd ch_x29) ch_x29.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x29) (OMA.TA_G2H3.succProd ch_x29) 6983769) = true := by
  decide +kernel
theorem ch_d29 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x29 ch_y29 6983769 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x28, ch_y28, 37047774)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d28 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x29 ch_y29 6983769 (by norm_num) ch_c29

def ch_x30 : List ℕ := [228223, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y30 : List ℕ := [487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c30 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x27, ch_y27, 537177), (ch_x29, ch_y29, 6983769)]
    27 ch_x30 ch_y30 228223 228223 (OMA.TA_G2H3.opens [257, 547] ch_x30) (OMA.TA_G2H3.succProd ch_x30) ch_x30.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x30) (OMA.TA_G2H3.succProd ch_x30) 228223) = true := by
  decide +kernel
theorem ch_d30 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x30 ch_y30 228223 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x27, ch_y27, 537177), (ch_x29, ch_y29, 6983769)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d27 C
    · exact ch_d29 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x30 ch_y30 228223 (by norm_num) ch_c30

def ch_x31 : List ℕ := [249727, 131071, 9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y31 : List ℕ := [228223, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c31 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x31 ch_y31 249727 249727 (OMA.TA_G2H3.opens [257, 547] ch_x31) (OMA.TA_G2H3.succProd ch_x31) ch_x31.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x31) (OMA.TA_G2H3.succProd ch_x31) 249727) = true := by
  decide +kernel
theorem ch_d31 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x31 ch_y31 249727 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x31 ch_y31 249727 (by norm_num) ch_c31

def ch_x32 : List ℕ := [9343, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y32 : List ℕ := [487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c32 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x30, ch_y30, 228223), (ch_x31, ch_y31, 249727)]
    27 ch_x32 ch_y32 50545 50545 (OMA.TA_G2H3.opens [257, 547] ch_x32) (OMA.TA_G2H3.succProd ch_x32) ch_x32.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x32) (OMA.TA_G2H3.succProd ch_x32) 50545) = true := by
  decide +kernel
theorem ch_d32 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x32 ch_y32 50545 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x30, ch_y30, 228223), (ch_x31, ch_y31, 249727)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d30 C
    · exact ch_d31 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x32 ch_y32 50545 (by norm_num) ch_c32

def ch_x33 : List ℕ := [228223, 18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y33 : List ℕ := [131071, 16381, 9343, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c33 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    28 ch_x33 ch_y33 228223 228223 (OMA.TA_G2H3.opens [257, 547] ch_x33) (OMA.TA_G2H3.succProd ch_x33) ch_x33.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x33) (OMA.TA_G2H3.succProd ch_x33) 228223) = true := by
  decide +kernel
theorem ch_d33 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x33 ch_y33 228223 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x33 ch_y33 228223 (by norm_num) ch_c33

def ch_x34 : List ℕ := [18541, 15607, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y34 : List ℕ := [16381, 9343, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c34 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x33, ch_y33, 228223)]
    28 ch_x34 ch_y34 113561 113561 (OMA.TA_G2H3.opens [257, 547] ch_x34) (OMA.TA_G2H3.succProd ch_x34) ch_x34.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x34) (OMA.TA_G2H3.succProd ch_x34) 113561) = true := by
  decide +kernel
theorem ch_d34 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x34 ch_y34 113561 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x33, ch_y33, 228223)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d33 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x34 ch_y34 113561 (by norm_num) ch_c34

def ch_x35 : List ℕ := [131071, 18541, 16381, 8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y35 : List ℕ := [15607, 9343, 487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c35 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    28 ch_x35 ch_y35 237885 237885 (OMA.TA_G2H3.opens [257, 547] ch_x35) (OMA.TA_G2H3.succProd ch_x35) ch_x35.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x35) (OMA.TA_G2H3.succProd ch_x35) 237885) = true := by
  decide +kernel
theorem ch_d35 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x35 ch_y35 237885 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x35 ch_y35 237885 (by norm_num) ch_c35

def ch_x36 : List ℕ := [8191, 1951, 1783, 1087, 223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y36 : List ℕ := [487, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c36 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x32, ch_y32, 50545), (ch_x34, ch_y34, 113561), (ch_x35, ch_y35, 237885)]
    31 ch_x36 ch_y36 8191 8191 (OMA.TA_G2H3.opens [257, 547] ch_x36) (OMA.TA_G2H3.succProd ch_x36) ch_x36.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x36) (OMA.TA_G2H3.succProd ch_x36) 8191) = true := by
  decide +kernel
theorem ch_d36 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x36 ch_y36 8191 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x32, ch_y32, 50545), (ch_x34, ch_y34, 113561), (ch_x35, ch_y35, 237885)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d32 C
    · exact ch_d34 C
    · exact ch_d35 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 31 ch_x36 ch_y36 8191 (by norm_num) ch_c36

def ch_x37 : List ℕ := [223, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y37 : List ℕ := [67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c37 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x25, ch_y25, 14665), (ch_x36, ch_y36, 8191)]
    28 ch_x37 ch_y37 446 446 (OMA.TA_G2H3.opens [257, 547] ch_x37) (OMA.TA_G2H3.succProd ch_x37) ch_x37.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x37) (OMA.TA_G2H3.succProd ch_x37) 446) = true := by
  decide +kernel
theorem ch_d37 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x37 ch_y37 446 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x25, ch_y25, 14665), (ch_x36, ch_y36, 8191)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d25 C
    · exact ch_d36 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x37 ch_y37 446 (by norm_num) ch_c37

def ch_x38 : List ℕ := [487, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y38 : List ℕ := [223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c38 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x38 ch_y38 1019 1019 (OMA.TA_G2H3.opens [257, 547] ch_x38) (OMA.TA_G2H3.succProd ch_x38) ch_x38.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x38) (OMA.TA_G2H3.succProd ch_x38) 1019) = true := by
  decide +kernel
theorem ch_d38 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x38 ch_y38 1019 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x38 ch_y38 1019 (by norm_num) ch_c38

def ch_x39 : List ℕ := [69247, 16333, 8167, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y39 : List ℕ := [15493, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c39 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    25 ch_x39 ch_y39 113522 113522 (OMA.TA_G2H3.opens [257, 547] ch_x39) (OMA.TA_G2H3.succProd ch_x39) ch_x39.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x39) (OMA.TA_G2H3.succProd ch_x39) 113522) = true := by
  decide +kernel
theorem ch_d39 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x39 ch_y39 113522 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x39 ch_y39 113522 (by norm_num) ch_c39

def ch_x40 : List ℕ := [8167, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y40 : List ℕ := [853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c40 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x39, ch_y39, 113522)]
    26 ch_x40 ch_y40 11838 11838 (OMA.TA_G2H3.opens [257, 547] ch_x40) (OMA.TA_G2H3.succProd ch_x40) ch_x40.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x40) (OMA.TA_G2H3.succProd ch_x40) 11838) = true := by
  decide +kernel
theorem ch_d40 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x40 ch_y40 11838 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x39, ch_y39, 113522)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d39 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x40 ch_y40 11838 (by norm_num) ch_c40

def ch_x41 : List ℕ := [524287, 131071, 130687, 15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y41 : List ℕ := [262111, 69247, 8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c41 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x41 ch_y41 524287 524287 (OMA.TA_G2H3.opens [257, 547] ch_x41) (OMA.TA_G2H3.succProd ch_x41) ch_x41.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x41) (OMA.TA_G2H3.succProd ch_x41) 524287) = true := by
  decide +kernel
theorem ch_d41 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x41 ch_y41 524287 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x41 ch_y41 524287 (by norm_num) ch_c41

def ch_x42 : List ℕ := [15493, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y42 : List ℕ := [8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c42 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x41, ch_y41, 524287)]
    26 ch_x42 ch_y42 49287 49287 (OMA.TA_G2H3.opens [257, 547] ch_x42) (OMA.TA_G2H3.succProd ch_x42) ch_x42.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x42) (OMA.TA_G2H3.succProd ch_x42) 49287) = true := by
  decide +kernel
theorem ch_d42 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x42 ch_y42 49287 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x41, ch_y41, 524287)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d41 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x42 ch_y42 49287 (by norm_num) ch_c42

def ch_x43 : List ℕ := [7995391, 524287, 138493, 69247, 16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y43 : List ℕ := [499711, 131071, 130687, 124561, 15493, 8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c43 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x43 ch_y43 10641317 10641317 (OMA.TA_G2H3.opens [257, 547] ch_x43) (OMA.TA_G2H3.succProd ch_x43) ch_x43.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x43) (OMA.TA_G2H3.succProd ch_x43) 10641317) = true := by
  decide +kernel
theorem ch_d43 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x43 ch_y43 10641317 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x43 ch_y43 10641317 (by norm_num) ch_c43

def ch_x44 : List ℕ := [69247, 16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y44 : List ℕ := [15493, 8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c44 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x43, ch_y43, 10641317)]
    31 ch_x44 ch_y44 106987 106987 (OMA.TA_G2H3.opens [257, 547] ch_x44) (OMA.TA_G2H3.succProd ch_x44) ch_x44.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x44) (OMA.TA_G2H3.succProd ch_x44) 106987) = true := by
  decide +kernel
theorem ch_d44 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x44 ch_y44 106987 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x43, ch_y43, 10641317)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d43 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 31 ch_x44 ch_y44 106987 (by norm_num) ch_c44

def ch_x45 : List ℕ := [16381, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y45 : List ℕ := [15493, 8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c45 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x44, ch_y44, 106987)]
    28 ch_x45 ch_y45 42038 42038 (OMA.TA_G2H3.opens [257, 547] ch_x45) (OMA.TA_G2H3.succProd ch_x45) ch_x45.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x45) (OMA.TA_G2H3.succProd ch_x45) 42038) = true := by
  decide +kernel
theorem ch_d45 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x45 ch_y45 42038 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x44, ch_y44, 106987)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d44 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x45 ch_y45 42038 (by norm_num) ch_c45

def ch_x46 : List ℕ := [31231, 8191, 1021, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y46 : List ℕ := [16381, 15493, 8167, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c46 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x46 ch_y46 31231 31231 (OMA.TA_G2H3.opens [257, 547] ch_x46) (OMA.TA_G2H3.succProd ch_x46) ch_x46.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x46) (OMA.TA_G2H3.succProd ch_x46) 31231) = true := by
  decide +kernel
theorem ch_d46 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x46 ch_y46 31231 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x46 ch_y46 31231 (by norm_num) ch_c46

def ch_x47 : List ℕ := [1777, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y47 : List ℕ := [1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c47 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x47 ch_y47 1777 1777 (OMA.TA_G2H3.opens [257, 547] ch_x47) (OMA.TA_G2H3.succProd ch_x47) ch_x47.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x47) (OMA.TA_G2H3.succProd ch_x47) 1777) = true := by
  decide +kernel
theorem ch_d47 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x47 ch_y47 1777 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x47 ch_y47 1777 (by norm_num) ch_c47

def ch_x48 : List ℕ := [249727, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y48 : List ℕ := [1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c48 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    24 ch_x48 ch_y48 429259 429259 (OMA.TA_G2H3.opens [257, 547] ch_x48) (OMA.TA_G2H3.succProd ch_x48) ch_x48.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x48) (OMA.TA_G2H3.succProd ch_x48) 429259) = true := by
  decide +kernel
theorem ch_d48 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x48 ch_y48 429259 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 24 ch_x48 ch_y48 429259 (by norm_num) ch_c48

def ch_x49 : List ℕ := [524221, 262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y49 : List ℕ := [249727, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c49 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    28 ch_x49 ch_y49 1636129 1636129 (OMA.TA_G2H3.opens [257, 547] ch_x49) (OMA.TA_G2H3.succProd ch_x49) ch_x49.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x49) (OMA.TA_G2H3.succProd ch_x49) 1636129) = true := by
  decide +kernel
theorem ch_d49 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x49 ch_y49 1636129 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x49 ch_y49 1636129 (by norm_num) ch_c49

def ch_x50 : List ℕ := [2526967, 524287, 262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y50 : List ℕ := [524221, 249727, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c50 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    25 ch_x50 ch_y50 4635902 4635902 (OMA.TA_G2H3.opens [257, 547] ch_x50) (OMA.TA_G2H3.succProd ch_x50) ch_x50.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x50) (OMA.TA_G2H3.succProd ch_x50) 4635902) = true := by
  decide +kernel
theorem ch_d50 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x50 ch_y50 4635902 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x50 ch_y50 4635902 (by norm_num) ch_c50

def ch_x51 : List ℕ := [262111, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y51 : List ℕ := [249727, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c51 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x49, ch_y49, 1636129), (ch_x50, ch_y50, 4635902)]
    26 ch_x51 ch_y51 397016 397016 (OMA.TA_G2H3.opens [257, 547] ch_x51) (OMA.TA_G2H3.succProd ch_x51) ch_x51.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x51) (OMA.TA_G2H3.succProd ch_x51) 397016) = true := by
  decide +kernel
theorem ch_d51 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x51 ch_y51 397016 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x49, ch_y49, 1636129), (ch_x50, ch_y50, 4635902)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d49 C
    · exact ch_d50 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x51 ch_y51 397016 (by norm_num) ch_c51

def ch_x52 : List ℕ := [524287, 28663, 8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y52 : List ℕ := [262111, 249727, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c52 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    22 ch_x52 ch_y52 524287 524287 (OMA.TA_G2H3.opens [257, 547] ch_x52) (OMA.TA_G2H3.succProd ch_x52) ch_x52.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x52) (OMA.TA_G2H3.succProd ch_x52) 524287) = true := by
  decide +kernel
theorem ch_d52 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x52 ch_y52 524287 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 22 ch_x52 ch_y52 524287 (by norm_num) ch_c52

def ch_x53 : List ℕ := [8191, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y53 : List ℕ := [1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c53 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x48, ch_y48, 429259), (ch_x51, ch_y51, 397016), (ch_x52, ch_y52, 524287)]
    26 ch_x53 ch_y53 24259 24259 (OMA.TA_G2H3.opens [257, 547] ch_x53) (OMA.TA_G2H3.succProd ch_x53) ch_x53.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x53) (OMA.TA_G2H3.succProd ch_x53) 24259) = true := by
  decide +kernel
theorem ch_d53 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x53 ch_y53 24259 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x48, ch_y48, 429259), (ch_x51, ch_y51, 397016), (ch_x52, ch_y52, 524287)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d48 C
    · exact ch_d51 C
    · exact ch_d52 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x53 ch_y53 24259 (by norm_num) ch_c53

def ch_x54 : List ℕ := [131071, 28663, 18541, 15607, 4327, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y54 : List ℕ := [9343, 8191, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c54 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x54 ch_y54 360040 360040 (OMA.TA_G2H3.opens [257, 547] ch_x54) (OMA.TA_G2H3.succProd ch_x54) ch_x54.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x54) (OMA.TA_G2H3.succProd ch_x54) 360040) = true := by
  decide +kernel
theorem ch_d54 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x54 ch_y54 360040 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x54 ch_y54 360040 (by norm_num) ch_c54

def ch_x55 : List ℕ := [16381, 15607, 9343, 8191, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y55 : List ℕ := [4327, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c55 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    26 ch_x55 ch_y55 24901 24901 (OMA.TA_G2H3.opens [257, 547] ch_x55) (OMA.TA_G2H3.succProd ch_x55) ch_x55.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x55) (OMA.TA_G2H3.succProd ch_x55) 24901) = true := by
  decide +kernel
theorem ch_d55 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x55 ch_y55 24901 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 26 ch_x55 ch_y55 24901 (by norm_num) ch_c55

def ch_x56 : List ℕ := [8191, 3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y56 : List ℕ := [4327, 1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c56 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x55, ch_y55, 24901)]
    25 ch_x56 ch_y56 8191 8191 (OMA.TA_G2H3.opens [257, 547] ch_x56) (OMA.TA_G2H3.succProd ch_x56) ch_x56.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x56) (OMA.TA_G2H3.succProd ch_x56) 8191) = true := by
  decide +kernel
theorem ch_d56 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x56 ch_y56 8191 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x55, ch_y55, 24901)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d55 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x56 ch_y56 8191 (by norm_num) ch_c56

def ch_x57 : List ℕ := [3583, 1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y57 : List ℕ := [1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c57 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x53, ch_y53, 24259), (ch_x54, ch_y54, 360040), (ch_x56, ch_y56, 8191)]
    28 ch_x57 ch_y57 3583 3583 (OMA.TA_G2H3.opens [257, 547] ch_x57) (OMA.TA_G2H3.succProd ch_x57) ch_x57.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x57) (OMA.TA_G2H3.succProd ch_x57) 3583) = true := by
  decide +kernel
theorem ch_d57 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x57 ch_y57 3583 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x53, ch_y53, 24259), (ch_x54, ch_y54, 360040), (ch_x56, ch_y56, 8191)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d53 C
    · exact ch_d54 C
    · exact ch_d56 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x57 ch_y57 3583 (by norm_num) ch_c57

def ch_x58 : List ℕ := [1951, 541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y58 : List ℕ := [1777, 1021, 853, 487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c58 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x57, ch_y57, 3583)]
    28 ch_x58 ch_y58 1951 1951 (OMA.TA_G2H3.opens [257, 547] ch_x58) (OMA.TA_G2H3.succProd ch_x58) ch_x58.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x58) (OMA.TA_G2H3.succProd ch_x58) 1951) = true := by
  decide +kernel
theorem ch_d58 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x58 ch_y58 1951 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x57, ch_y57, 3583)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d57 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x58 ch_y58 1951 (by norm_num) ch_c58

def ch_x59 : List ℕ := [541, 271, 127, 73, 61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y59 : List ℕ := [487, 223, 67, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c59 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x40, ch_y40, 11838), (ch_x42, ch_y42, 49287), (ch_x45, ch_y45, 42038), (ch_x46, ch_y46, 31231), (ch_x47, ch_y47, 1777), (ch_x58, ch_y58, 1951)]
    28 ch_x59 ch_y59 843 843 (OMA.TA_G2H3.opens [257, 547] ch_x59) (OMA.TA_G2H3.succProd ch_x59) ch_x59.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x59) (OMA.TA_G2H3.succProd ch_x59) 843) = true := by
  decide +kernel
theorem ch_d59 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x59 ch_y59 843 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x40, ch_y40, 11838), (ch_x42, ch_y42, 49287), (ch_x45, ch_y45, 42038), (ch_x46, ch_y46, 31231), (ch_x47, ch_y47, 1777), (ch_x58, ch_y58, 1951)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d40 C
    · exact ch_d42 C
    · exact ch_d45 C
    · exact ch_d46 C
    · exact ch_d47 C
    · exact ch_d58 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x59 ch_y59 843 (by norm_num) ch_c59

def ch_x60 : List ℕ := [61, 37, 31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y60 : List ℕ := [3, 13]
set_option maxHeartbeats 0 in
theorem ch_c60 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x2, ch_y2, 2121), (ch_x4, ch_y4, 1951), (ch_x37, ch_y37, 446), (ch_x38, ch_y38, 1019), (ch_x59, ch_y59, 843)]
    28 ch_x60 ch_y60 61 61 (OMA.TA_G2H3.opens [257, 547] ch_x60) (OMA.TA_G2H3.succProd ch_x60) ch_x60.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x60) (OMA.TA_G2H3.succProd ch_x60) 61) = true := by
  decide +kernel
theorem ch_d60 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x60 ch_y60 61 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x2, ch_y2, 2121), (ch_x4, ch_y4, 1951), (ch_x37, ch_y37, 446), (ch_x38, ch_y38, 1019), (ch_x59, ch_y59, 843)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d2 C
    · exact ch_d4 C
    · exact ch_d37 C
    · exact ch_d38 C
    · exact ch_d59 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 28 ch_x60 ch_y60 61 (by norm_num) ch_c60

def ch_x61 : List ℕ := [31, 19, 17, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y61 : List ℕ := [3, 13]
set_option maxHeartbeats 0 in
theorem ch_c61 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x60, ch_y60, 61)]
    25 ch_x61 ch_y61 31 31 (OMA.TA_G2H3.opens [257, 547] ch_x61) (OMA.TA_G2H3.succProd ch_x61) ch_x61.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x61) (OMA.TA_G2H3.succProd ch_x61) 31) = true := by
  decide +kernel
theorem ch_d61 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x61 ch_y61 31 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x60, ch_y60, 61)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact ch_d60 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 25 ch_x61 ch_y61 31 (by norm_num) ch_c61

def ch_x62 : List ℕ := [37, 31, 19, 5, 7, 11, 23, 43, 137, 257, 547]
def ch_y62 : List ℕ := [17, 3, 13]
set_option maxHeartbeats 0 in
theorem ch_c62 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] []
    23 ch_x62 ch_y62 37 37 (OMA.TA_G2H3.opens [257, 547] ch_x62) (OMA.TA_G2H3.succProd ch_x62) ch_x62.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x62) (OMA.TA_G2H3.succProd ch_x62) 37) = true := by
  decide +kernel
theorem ch_d62 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x62 ch_y62 37 → False :=
  OMA.TA_G2H3.chunk_sound C [] (fun _ _ _ hmem => absurd hmem List.not_mem_nil) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 23 ch_x62 ch_y62 37 (by norm_num) ch_c62

def ch_x63 : List ℕ := [5, 7, 11, 23, 43, 137, 257, 547]
def ch_y63 : List ℕ := [3, 13]
set_option maxHeartbeats 0 in
theorem ch_c63 : OMA.TA_G2H3.search 2188 4374 ch_cLo ch_cHi 6561 7 8 [257, 547] [(ch_x61, ch_y61, 31), (ch_x62, ch_y62, 37)]
    27 ch_x63 ch_y63 5 5 (OMA.TA_G2H3.opens [257, 547] ch_x63) (OMA.TA_G2H3.succProd ch_x63) ch_x63.prod (OMA.TA_G2H3.candsA 6561 8 (OMA.TA_G2H3.opens [257, 547] ch_x63) (OMA.TA_G2H3.succProd ch_x63) 5) = true := by
  decide +kernel
theorem ch_d63 {P : Finset ℕ} (C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547]) : OMA.TA_G2H3.St P ch_x63 ch_y63 5 → False :=
  OMA.TA_G2H3.chunk_sound C [(ch_x61, ch_y61, 31), (ch_x62, ch_y62, 37)] (fun X Y M hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ch_d61 C
    · exact ch_d62 C) ch_hcLo ch_hcHi (by norm_num) (by norm_num) (by norm_num) 27 ch_x63 ch_y63 5 (by norm_num) ch_c63


theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro a P ha _ _ _ pr base ends hled eqn hn13
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have h3 : c ∣ 3 ^ 7 := by convert hd using 1; norm_num
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3))
  have hCl : ∀ c ∈ ([257, 547] : List ℕ), ∀ p ∈ P, ¬ c ∣ p + 1 := by
    intro c hc p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (ends p hp).1
    · exact (ends p hp).2
  have C : OMA.TA_G2H3.Ctx P 2188 4374 262 8 8 [257, 547] :=
    OMA.TA_G2H3.ctx_of_eq (by norm_num) (by norm_num) (by norm_num) ha pr hK3 eqn hCl hled
      (fun p hp hd => hled (hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hp)))
  have hs0 : OMA.TA_G2H3.St P ch_x63 ch_y63 5 := by
    refine ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp5 => ?_⟩
    · simp only [ch_x63, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact base (by decide) | assumption
    · simp only [ch_y63, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> first | exact fun hm => (pr 3 hm).2.2 rfl | assumption
    · have hpp := (pr p hp).1; have hp2 := (pr p hp).2.1; have hp3 := (pr p hp).2.2
      interval_cases p <;> first | exact absurd rfl hp2 | exact absurd rfl hp3 | exact absurd hpp (by norm_num)
  exact ch_d63 C (by
    have hj := OMA.TA_G2H3.gap_jump C hs0
    have hM : max 5 (OMA.TA_G2H3.gapLB 2188 4374 ch_x63.prod (OMA.TA_G2H3.succProd ch_x63)) = 5 := by decide
    rwa [hM] at hj)

end OMA.TA_G2H3.Run

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H3 := OMA.TA_G2H3.Run.step_proof
