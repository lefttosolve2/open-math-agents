import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
# The large supplier of 499 bounds the binary exponent

Credit: @manolosake. The finite window bounds use the weighted forest
from the ancestor reduction and the occupied shifts from PR 58465.
-/

namespace OddFourHighProof

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

def maxList (base : ℚ) : List ℚ → ℚ
  | [] => base
  | x :: xs => max x (maxList base xs)

private theorem maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right ..)

private theorem le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
    x ≤ maxList b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

def primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

def parentTail (K r : ℕ) : ℚ :=
  let n := (2*((K:ℚ)+1)*r)
  n/(n-2)

def windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
  maxList (parentTail K r) ((List.range K).map fun i =>
    let q := primeParent r i
    if permitted q then abundance q * w q else 1)

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.mp he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

private theorem tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
    (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
  have hk : 0 ≤ (K:ℚ)*r := by positivity
  have hz : (q:ℚ)≠0 := by linarith
  have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
    simp only [abundance, potential, if_pos hq]
    field_simp
  rw [id, parentTail]
  apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
  nlinarith

theorem parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
    (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
  have q2 : 2 < q := by have h := pq.two_le; omega
  have r2 : 2 < r := by have h := pr.two_le; omega
  obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
  by_cases h : t ≤ K
  · have hi : t-1 < K := by omega
    have he' : primeParent r (t-1) = q := by
      rw [primeParent, show t-1+1=t by omega]
      omega
    apply le_maxList_of_mem
    apply List.mem_map.mpr
    refine ⟨t-1, List.mem_range.mpr hi, ?_⟩
    simp only [he', hp, if_true]
  · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
    apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
    rw [he]
    exact Nat.mul_le_mul_right r (by omega)

structure ParentWeight where
  prime : ℕ
  width : ℕ
  cap : ℚ
deriving Repr

def profileWeight (rows : List ParentWeight) (p : ℕ) : ℚ :=
  match rows.find? (fun e => e.prime == p) with
  | some e => e.cap
  | none => potential p

def seededProfileOK (seeded : Finset ℕ) (P : ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun e => decide (1 ≤ e.cap ∧ e.cap ≤ potential e.prime ∧
    (e.prime ∉ seeded → windowValue P e.width (profileWeight rows) e.prime ≤ e.cap))

theorem seededProfile_bounds {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List ParentWeight}
    (h : seededProfileOK seeded P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
  unfold profileWeight
  cases he : rows.find? (fun e => e.prime == p) with
  | none => exact ⟨potential_ge_one _,le_rfl⟩
  | some e =>
    have eq : e.prime = p := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == p) he
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.1,eq ▸ hv.2.1⟩

def permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
  decide (¬q ∣ c ∧ q ∉ D) &&
    (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

theorem permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
    (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
  simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hc, hD⟩, ?_⟩
  intro i _
  by_cases hi : q ≤ i+2
  · exact Or.inl hi
  · refine Or.inr fun hd => ?_
    rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

section

def directedProfileOK (special : Finset ℕ) (edge : ℕ → ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun row => decide (1 ≤ row.cap ∧ row.cap ≤ potential row.prime ∧
    (row.prime ∉ special → windowValue (edge row.prime) row.width (profileWeight rows) row.prime ≤ row.cap))

theorem directed_profile_ranges {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) :
    seededProfileOK (rows.map ParentWeight.prime).toFinset (fun _ => false) rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have cert := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  apply decide_eq_true
  refine ⟨cert.1,cert.2.1,?_⟩
  intro absent
  exact (absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩))).elim

theorem directed_profile_child {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) {p r : ℕ}
    (pp : p.Prime) (p2 : p≠2) (pr : r.Prime) (r2 : r≠2) (div : r∣1+p)
    (ok : edge r p = true) (ordinary : r∉special) :
    abundance p*profileWeight rows p ≤ profileWeight rows r := by
  have range (q : ℕ) := (seededProfile_bounds (directed_profile_ranges checked) q).2
  cases found : rows.find? (fun row => row.prime == r) with
  | none =>
    rw [show profileWeight rows r=potential r by simp only [profileWeight,found]]
    apply (mul_le_mul_of_nonneg_left (range p) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have := pp.two_le; omega) (by have := pr.two_le; omega)
    exact child_size pp p2 pr r2 div
  | some row =>
    have hr : row.prime=r := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == r) found
    have data := of_decide_eq_true (List.all_eq_true.mp checked row (List.mem_of_find?_eq_some found))
    have small := parent_window_bound (edge r) row.width (profileWeight rows) range pp p2 pr r2 div ok
    rw [show profileWeight rows r=row.cap by simp only [profileWeight,found]]
    exact small.trans (hr ▸ data.2.2 (fun h => ordinary (hr ▸ h)))

private theorem abundance_reciprocal {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

theorem five_directed_weighted_leaves {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true)
    {a e : ℕ} {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) → edge r p=true)
    (exception : ∀ p∈P, ∀ r∈P, r∈special → r∣1+p →
      abundance p*profileWeight rows p ≤ profileWeight rows r) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q := by
  let β (p : ℕ) := abundance p*profileWeight rows p
  have hB (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := seededProfile_bounds (directed_profile_ranges checked) p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have nonneg : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← abundance_reciprocal (prime p hp).1.pos]
      exact le_mul_of_one_le_right nonneg bounds.1
    · change abundance p*profileWeight rows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 nonneg
  have hK (c : ℕ) (cp : c.Prime) (dc : c∣5^e) : c∈({5}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow dc))
  obtain ⟨L,sub,leaves,lower⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime hK (by positivity) balance β hB
      (fun p hp r hr div minimal _ => by
        have d : r∣1+p := by simpa only [Nat.add_comm 1 p] using div
        have edgeStep : abundance p*profileWeight rows p ≤ profileWeight rows r := by
          by_cases h : r∈special
          · exact exception p hp r hr h d
          · have min' : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c :=
              fun c cp c2 c5 hd => minimal c cp c2 (fun h => c5 (Finset.mem_singleton.mp h))
                (by simpa only [Nat.add_comm 1 p] using hd)
            exact directed_profile_child checked (prime p hp).1 (prime p hp).2
              (prime r hr).1 (prime r hr).2 d (permitted p hp r hr d min') h
        have nonneg : 0≤abundance r := by unfold abundance; positivity
        simpa only [β,abundance_reciprocal (prime r hr).1.pos] using
          (mul_le_mul_of_nonneg_left edgeStep nonneg))
  refine ⟨L,sub,fun q hq c cp c2 div => Finset.mem_singleton.mp (leaves q hq c cp c2 div),?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using lower

end

section

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def directedRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^20)+1/(4*(5:ℚ)^8))

private abbrev rootWeight (rows : List ParentWeight) (q : ℕ) : ℚ :=
  abundance q * profileWeight rows q

def directedRootFactor (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤30000 then
      if p.Prime then rootWeight rows p else 1
    else if permittedParent 1 ∅ p then terminalFactor p else 1
  else 1

def directedRootUnfilteredRectangle (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFactor rows i j

/-- The root rectangle after excluding indices whose corresponding prime is absent. -/
def directedRootFilteredFactor (keep : ℕ → Bool) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  if keep (2^i*5^j-1) then directedRootFactor rows i j else 1

def directedRootRectangle (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFilteredFactor keep rows i j

variable {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List ParentWeight}

private theorem rootWeight_nonneg (checked : seededProfileOK seeded allowed rows = true) (q : ℕ) : 0 ≤ rootWeight rows q :=
  mul_nonneg (by unfold abundance; positivity)
    (zero_le_one.trans (seededProfile_bounds checked q).1)

private theorem rootWeight_one (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight rows q := by
  have pos : (0 : ℚ) < q := by exact_mod_cast hq
  apply one_le_mul_of_one_le_of_one_le _ (seededProfile_bounds checked q).1
  unfold abundance
  exact (one_le_div pos).mpr (by linarith)

private theorem rootWeight_le (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 2 < q) : rootWeight rows q ≤ terminalFactor q := by
  rw [← charge_eq hq]
  exact mul_le_mul_of_nonneg_left (seededProfile_bounds checked q).2
    (by unfold abundance; positivity)

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.mp h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm

private theorem rootFactor_one (checked : seededProfileOK seeded allowed rows = true) (k j : ℕ) : 1 ≤ directedRootFactor rows k j := by
  unfold directedRootFactor
  dsimp only
  split_ifs with ho hcut hp
  · exact rootWeight_one checked hp.pos
  · rfl
  · unfold terminalFactor
    have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
    exact (one_le_div (by linarith)).mpr (by linarith)
  · rfl
  · rfl

private theorem rootWeight_le_factor (checked : seededProfileOK seeded allowed rows = true) {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ directedRootFactor rows k j := by
  have ep : 2^k*5^j-1=q := by omega
  have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
  simp only [directedRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
  split
  · exact le_rfl
  · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

private theorem filteredFactor_one (checked : seededProfileOK seeded allowed rows = true)
    (keep : ℕ → Bool) (k j : ℕ) : 1 ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  split
  · exact rootFactor_one checked k j
  · exact le_rfl

private theorem rootWeight_le_filtered (checked : seededProfileOK seeded allowed rows = true)
    {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (kept : keep q = true)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) :
    rootWeight rows q ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  rw [show 2^k*5^j-1=q by omega, kept, if_pos rfl]
  exact rootWeight_le_factor checked hq hq2 ho he

private theorem rectangle_root_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 20 ∧ J q < 9 ∧
      Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ directedRootRectangle keep rows := by
  classical
  let key (q : ℕ) := (K q, J q)
  let F (x : ℕ × ℕ) := directedRootFilteredFactor keep rows x.1 x.2
  have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
    intro q hq r hr eq
    have hk : K q = K r := congrArg Prod.fst eq
    have hj : J q = J r := congrArg Prod.snd eq
    have e := (index q hq).2.2.2.2
    rw [hk, hj, ← (index r hr).2.2.2.2] at e
    omega
  have sub : S.image key ⊆ (Finset.Icc 1 20) ×ˢ (Finset.range 9) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
      Finset.mem_range.mpr (index q hq).2.2.1⟩
  calc
    _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le_filtered checked (hp q hq).1 (hp q hq).2 (kept q hq)
        (index q hq).2.2.2.1 (index q hq).2.2.2.2)
    _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
    _ ≤ ∏ x ∈ (Finset.Icc 1 20) ×ˢ (Finset.range 9), F x :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun x _ => zero_le_one.trans (filteredFactor_one checked keep x.1 x.2)) (fun x _ _ => filteredFactor_one checked keep x.1 x.2)
    _ = _ := Finset.prod_product _ _ F

private def fiberCap (j : ℕ) : ℚ :=
  let u : ℕ := 2^20*5^j
  (u : ℚ)/((u : ℚ)-2)

private theorem large_first_index_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, 2 < q)
    (index : ∀ q ∈ S, 20 < K q ∧ J q < 9 ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range 9, fiberCap j := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 9) (g := J)
    (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
  refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
  intro j _
  let T := S.filter fun q => J q = j
  have sub : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (hp q (sub hq)))
    _ ≤ fiberCap j := by
      have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      apply fiber_bound (u := 2^20*5^j) (by omega)
      intro q hq
      have eq := (Finset.mem_filter.mp hq).2
      obtain ⟨hk, _, he⟩ := index q (sub hq)
      refine ⟨K q - 20, by omega, ?_⟩
      calc
        q+1 = 2^(K q)*5^j := eq ▸ he
        _ = 2^(K q-20)*(2^20*5^j) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

private theorem product_non_three (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (ne_three : ∀ q ∈ S, q ≠ 3)
    (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∏ q ∈ S, rootWeight rows q ≤ directedRootRectangle keep rows/(1-directedRootTailLoss) := by
  classical
  choose! K J form using (fun q hq =>
    root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
  let C := S.filter fun q => J q < 9
  let Z := S.filter fun q => ¬ J q < 9
  let D := C.filter fun q => K q ≤ 20
  let T := C.filter fun q => ¬ K q ≤ 20
  have csub : C ⊆ S := Finset.filter_subset _ _
  have zsub : Z ⊆ S := Finset.filter_subset _ _
  have dsub : D ⊆ C := Finset.filter_subset _ _
  have tsub : T ⊆ C := Finset.filter_subset _ _
  have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
  have rect := rectangle_root_product checked D K J (fun q hq => prime q (csub (dsub hq)))
    (fun q hq => kept q (csub (dsub hq))) (by
    intro q hq
    obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
    exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
  have tailK := large_first_index_product checked T K J (fun q hq => gt q (csub (tsub hq))) (by
    intro q hq
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
      (form q (csub (tsub hq))).2.2⟩)
  have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^9/((5:ℚ)^9-3) := by
    refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
    apply zleaf_bound (z := 5) (by decide) 9 (by decide)
    intro q hq
    obtain ⟨hk, _, he⟩ := form q (zsub hq)
    exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
  have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
  have rect_nn := (nn D).trans rect
  have cap_nn := (nn T).trans tailK
  have caps : (∏ j ∈ Finset.range 9, fiberCap j)*((5:ℚ)^9/((5:ℚ)^9-3)) ≤
      1/(1-directedRootTailLoss) := by decide +kernel
  calc
    _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 9) (rootWeight rows)).symm
    _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 20) (rootWeight rows)]
    _ ≤ (directedRootRectangle keep rows*(∏ j ∈ Finset.range 9, fiberCap j))*((5:ℚ)^9/((5:ℚ)^9-3)) :=
      mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
    _ = directedRootRectangle keep rows*((∏ j ∈ Finset.range 9, fiberCap j)*((5:ℚ)^9/((5:ℚ)^9-3))) := mul_assoc _ _ _
    _ ≤ directedRootRectangle keep rows*(1/(1-directedRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
    _ = _ := by ring

/-- A uniform certificate for every finite root set supported on two and five. -/
theorem five_directed_root_product_bound (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangle keep rows/(1-directedRootTailLoss) := by
  classical
  let S := L.filter fun q => ¬q=3
  have sub : S ⊆ L := Finset.filter_subset _ _
  have rest := product_non_three checked S (fun q hq => prime q (sub hq)) (fun q hq => kept q (sub hq))
    (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
  have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight rows q ≤ (abundance 3*profileWeight rows 3) := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
    · rw [Finset.prod_empty]
      exact rootWeight_one checked (by decide)
  calc
    _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight rows q)*(∏ q ∈ S, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) (rootWeight rows)).symm
    _ ≤ (abundance 3*profileWeight rows 3)*(directedRootRectangle keep rows/(1-directedRootTailLoss)) :=
      mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
    _ = _ := by ring

end

theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

theorem five_odd_core_small_primes {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P) :
    ∀ p ≤ 85, p ∈ P ↔ p ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) := by
  intro p small
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  change p ∈ P ↔ p ∈ D
  refine ⟨fun hp => ?_,fun h => core h⟩
  by_contra absent
  have grew : insert p D ⊆ P := Finset.insert_subset hp core
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent,
    show (∏ q ∈ D, (q+1)) = 264110109208461967360000000 by decide +kernel,
    show (∏ q ∈ D, q) = 133597401152914293061087803 by decide +kernel] at bound
  omega

def oddFourCore : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}

def oddFourSlots : List (ℕ × ℕ) := [(7,13),(13,103),(19,37),(31,61),(37,73),(79,157),(157,313)]

def oddFourSlotFloor (large : Bool) (p : ℕ) : Prop :=
  if large then 102793≤p else p=997 ∨ 102793≤p

def oddFourTrialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def oddFourSlotGate (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
    ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) &&
  (if large then decide (499∣p+1 → 102793≤p) else decide (499∣p+1 → p=997 ∨ 102793≤p)) &&
  oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) &&
  oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

theorem odd_four_slot_gate_true {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourSlotFloor large p) :
    ∀ p∈P, oddFourSlotGate missing large p = true := by
  obtain ⟨close,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (h : c≠5) : c∉({5}:Finset ℕ) := fun t => h (Finset.mem_singleton.mp t)
  have no3 := blocked 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slots : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1≠5 ∧ s.1∣s.2+1 ∧ s.2∈oddFourCore :=
    by decide +kernel
  intro p hp
  have small : 85<p ∨ p∈oddFourCore := by
    by_cases le : p≤85
    · exact Or.inr ((five_odd_core_small_primes balance core p le).mp hp)
    · exact Or.inl (by omega)
  have mod3 : p=3 ∨ p%3=1 := by
    by_cases same : p=3
    · exact Or.inl same
    have nz : p%3≠0 := fun h => same
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have n2 := no2mod3 p hp
    exact Or.inr (by omega)
  have opening : decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
      ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) = true :=
    decide_eq_true ⟨mod3,small,fun h => absent (h ▸ hp),no3 p hp,no313 p hp,
      fun div => absent (close missing mp m2 (single5 m5) p hp div)⟩
  have lower : (if large then decide (499∣p+1 → 102793≤p)
      else decide (499∣p+1 → p=997 ∨ 102793≤p)) = true := by
    cases large
    · change decide (499∣p+1 → p=997 ∨ 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
    · change decide (499∣p+1 → 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
  have slot : oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨sp,s2,s5,div,mem⟩ := slots s hs
    apply decide_eq_true
    refine or_iff_not_imp_right.mpr fun d => ?_
    exact unique s.1 sp s2 (single5 s5) p hp s.2 (core mem) (by simpa using d) div
  have trial : oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p)) = true := by
    have nonunit : ∀ d∈oddFourTrialDivisors, 1<d := by decide +kernel
    apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    by_cases h : p≤d
    · exact Or.inl h
    · right
      intro div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with one|eq
      · have lo := nonunit d hd
        omega
      · omega
  unfold oddFourSlotGate
  rw [opening,lower,slot,trial]
  rfl

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHighSpecial : Finset ℕ := {3,7,13,19,31,37,79,157,313,499}

def oddFourHighTrialDivisors : List ℕ :=
  [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
    167,173,179,181,191,193,197,199]

def oddFourHighGate (p : ℕ) : Bool :=
  oddFourSlotGate 11 true p &&
  oddFourHighTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

def oddFourHighKeep (p : ℕ) : Bool :=
  if p≤30000 then oddFourHighGate p else true

private theorem odd_four_high_gate_true {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → 102793≤p) : ∀ p∈P, oddFourHighGate p = true := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have gate := odd_four_slot_gate_true (large:=true) prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 floor499
  have nonunit : ∀ d∈oddFourHighTrialDivisors, 1<d := by decide +kernel
  intro p hp
  simp only [oddFourHighGate,Bool.and_eq_true]
  refine ⟨gate p hp,List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  by_cases h : p≤d
  · exact Or.inl h
  · right
    intro div
    rcases (Nat.dvd_prime (prime p hp).1).mp div with one|eq
    · have lo := nonunit d hd
      omega
    · omega

set_option maxRecDepth 12000 in
theorem five_odd_four_high_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHighSpecial (fun _ => oddFourHighGate) rows = true)
    (highCap : (102794/102792:ℚ)≤profileWeight rows 499)
    (slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle oddFourHighKeep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → 102793≤p) : False := by
  have gate := odd_four_high_gate_true prime balance odd no2mod3 core no313 floor499
  have allowed (p : ℕ) (hp : p∈P) (r : ℕ) (_hr : r∈P) (_div : r∣1+p)
      (_min : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) :
      (fun _ => oddFourHighGate) r p = true := gate p hp
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ s.2∈oddFourCore := by decide +kernel
  have specialData : ∀ r∈oddFourHighSpecial, r=3 ∨ r=313 ∨ r=499 ∨
      ∃ s∈oddFourSlots, s.1=r := by
    decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourHighSpecial)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have big : 102793≤p := floor499 p hp dr
      have bigQ : (102793:ℚ)≤p := by exact_mod_cast big
      have p2 : 2<p := by omega
      calc
        abundance p*profileWeight rows p ≤ abundance p*potential p :=
          mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
        _ = terminalFactor p := charge_eq p2
        _ ≤ 102794/102792 := by
          unfold terminalFactor
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        _ ≤ profileWeight rows 499 := highCap
    · obtain ⟨sp,s2,s5,sd,mem⟩ := slotData s hs
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 (core mem) (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance allowed special
  have keep (p : ℕ) (hp : p∈L) : oddFourHighKeep p = true := by
    unfold oddFourHighKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFourHighKeep) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range p).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality

/-- A profile row checks each candidate only until it is excluded or its weight is bounded. -/
theorem windowValue_le_of_cases {permitted : ℕ → Bool} {K r : ℕ} {w : ℕ → ℚ} {cap : ℚ}
    (one : 1≤cap) (tail : parentTail K r≤cap)
    (entries : ∀ i : Fin K, permitted (primeParent r i.val)=false ∨
      abundance (primeParent r i.val)*w (primeParent r i.val)≤cap) :
    windowValue permitted K w r≤cap := by
  have maxBound (xs : List ℚ) (all : ∀ x∈xs, x≤cap) : maxList (parentTail K r) xs≤cap := by
    induction xs with
    | nil => exact tail
    | cons x xs ih =>
      change max x (maxList (parentTail K r) xs)≤cap
      exact max_le (all x List.mem_cons_self) (ih (fun y hy => all y (List.mem_cons_of_mem x hy)))
  unfold windowValue
  apply maxBound
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain excluded | charge := entries ⟨i,List.mem_range.mp hi⟩
  · change permitted (primeParent r i) = false at excluded
    simpa only [excluded,Bool.false_eq_true,if_false] using one
  · change abundance (primeParent r i)*w (primeParent r i)≤cap at charge
    change (if permitted (primeParent r i) then abundance (primeParent r i)*w (primeParent r i) else 1)≤cap
    split
    · exact charge
    · exact one

def oddFourHighRows : List ParentWeight := [
  ⟨3, 0, 1/1⟩,
  ⟨7, 0, 35840/32919⟩,
  ⟨13, 0, 33280/32919⟩,
  ⟨19, 0, 48640/46671⟩,
  ⟨31, 0, 158720/155811⟩,
  ⟨37, 0, 47360/46671⟩,
  ⟨61, 7, 156160/155811⟩,
  ⟨73, 13, 46720/46671⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 7, 32960/32919⟩,
  ⟨127, 13, 31750/31731⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 1, 127360/127029⟩,
  ⟨313, 0, 1/1⟩,
  ⟨397, 29, 127040/127029⟩,
  ⟨487, 11, 155840/155811⟩,
  ⟨499, 0, 51397/51396⟩,
  ⟨823, 39, 32920/32919⟩,
  ⟨1249, 12, 199840/199827⟩,
  ⟨1279, 1, 163712/163611⟩,
  ⟨1459, 1, 46688/46671⟩,
  ⟨1999, 4, 127936/127923⟩,
  ⟨2539, 1, 63475/63462⟩,
  ⟨2557, 1, 163648/163611⟩,
  ⟨2917, 15, 46672/46671⟩,
  ⟨4999, 15, 79984/79983⟩,
  ⟨5077, 24, 126925/126924⟩,
  ⟨5113, 6, 163616/163611⟩,
  ⟨5119, 24, 127975/127974⟩,
  ⟨8191, 1, 163820/163809⟩,
  ⟨9739, 1, 155824/155811⟩,
  ⟨12703, 9, 127030/127029⟩,
  ⟨12799, 9, 127990/127989⟩,
  ⟨15991, 1, 127928/127923⟩,
  ⟨16381, 9, 163810/163809⟩,
  ⟨19477, 1, 155816/155811⟩,
  ⟨20479, 6, 143353/143352⟩,
  ⟨24979, 1, 199832/199827⟩,
  ⟨31981, 3, 127924/127923⟩,
  ⟨38953, 3, 155812/155811⟩,
  ⟨40903, 3, 163612/163611⟩,
  ⟨41149, 3, 164596/164595⟩,
  ⟨49957, 3, 199828/199827⟩,
  ⟨58339, 3, 233356/233355⟩
]

def oddFourHighRootCaps : List ℚ := [390625000/390262131, 659200000/599675679, 655360000000000000000/522597046365696582567, 640000000000000000/625597395980689899, 1024000000000/973818594189, 250000000000/249997400001, 1280000000/1269208269, 655360000000000000/654442298445763611, 12800000000000/12798899872011, 2560000000000/2559479936013, 163840000000000000000/163833589350816025599, 29360128000000000/29358370331153919, 26843545600000000000/26838455656873123809, 1073741824000000000/1073714519107624959, 26843545600000000000000/26843477438372106649599, 1073741824000000000000000/1073741550950812266495999, 562949953421312000000000000000/562941019322842226691042495693, 2748779069440000000000000/2748774868156688794255359, 42949672960000/42949508857857, 40960000000/40959999999]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_0 :
    let row : ParentWeight := ⟨3, 0, 1/1⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_1 :
    let row : ParentWeight := ⟨7, 0, 35840/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_2 :
    let row : ParentWeight := ⟨13, 0, 33280/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_3 :
    let row : ParentWeight := ⟨19, 0, 48640/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_4 :
    let row : ParentWeight := ⟨31, 0, 158720/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_5 :
    let row : ParentWeight := ⟨37, 0, 47360/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_6 :
    let row : ParentWeight := ⟨61, 7, 156160/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_7 :
    let row : ParentWeight := ⟨73, 13, 46720/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_8 :
    let row : ParentWeight := ⟨79, 0, 316/313⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_9 :
    let row : ParentWeight := ⟨103, 7, 32960/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_10 :
    let row : ParentWeight := ⟨127, 13, 31750/31731⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_11 :
    let row : ParentWeight := ⟨157, 0, 314/313⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_12 :
    let row : ParentWeight := ⟨199, 1, 127360/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_13 :
    let row : ParentWeight := ⟨313, 0, 1/1⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_14 :
    let row : ParentWeight := ⟨397, 29, 127040/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_15 :
    let row : ParentWeight := ⟨487, 11, 155840/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_16 :
    let row : ParentWeight := ⟨499, 0, 51397/51396⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_17 :
    let row : ParentWeight := ⟨823, 39, 32920/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_18 :
    let row : ParentWeight := ⟨1249, 12, 199840/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_19 :
    let row : ParentWeight := ⟨1279, 1, 163712/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_20 :
    let row : ParentWeight := ⟨1459, 1, 46688/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_21 :
    let row : ParentWeight := ⟨1999, 4, 127936/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_22 :
    let row : ParentWeight := ⟨2539, 1, 63475/63462⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_23 :
    let row : ParentWeight := ⟨2557, 1, 163648/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_24 :
    let row : ParentWeight := ⟨2917, 15, 46672/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_25 :
    let row : ParentWeight := ⟨4999, 15, 79984/79983⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_26 :
    let row : ParentWeight := ⟨5077, 24, 126925/126924⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_27 :
    let row : ParentWeight := ⟨5113, 6, 163616/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_28 :
    let row : ParentWeight := ⟨5119, 24, 127975/127974⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_29 :
    let row : ParentWeight := ⟨8191, 1, 163820/163809⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_30 :
    let row : ParentWeight := ⟨9739, 1, 155824/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_31 :
    let row : ParentWeight := ⟨12703, 9, 127030/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_32 :
    let row : ParentWeight := ⟨12799, 9, 127990/127989⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_33 :
    let row : ParentWeight := ⟨15991, 1, 127928/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_34 :
    let row : ParentWeight := ⟨16381, 9, 163810/163809⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_35 :
    let row : ParentWeight := ⟨19477, 1, 155816/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_36 :
    let row : ParentWeight := ⟨20479, 6, 143353/143352⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_37 :
    let row : ParentWeight := ⟨24979, 1, 199832/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_38 :
    let row : ParentWeight := ⟨31981, 3, 127924/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_39 :
    let row : ParentWeight := ⟨38953, 3, 155812/155811⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_40 :
    let row : ParentWeight := ⟨40903, 3, 163612/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_41 :
    let row : ParentWeight := ⟨41149, 3, 164596/164595⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_42 :
    let row : ParentWeight := ⟨49957, 3, 199828/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_row_43 :
    let row : ParentWeight := ⟨58339, 3, 233356/233355⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourHighSpecial →
        windowValue oddFourHighGate row.width (profileWeight oddFourHighRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_1 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 j =
      (390625000/390262131:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 0 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 2 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 4 = (200000/199827:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1249≤30000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 6 = (15625/15624:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31249≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31249 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 1 8 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^1*5^8-1)=true := by decide +kernel
    have parity : Odd (1+8:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^8-1)=781249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬781249≤30000 := by decide
    have allowed : permittedParent 1 ∅ 781249 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_2 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 j =
      (659200000/599675679:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 1 = (51200/46671:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 19≤30000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 3 = (12875/12849:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 499≤30000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 5 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 7 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^2*5^7-1)=true := by decide +kernel
    have parity : Odd (2+7:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^7-1)=312499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬312499≤30000 := by decide
    have allowed : permittedParent 1 ∅ 312499 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_3 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 j =
      (655360000000000000000/522597046365696582567:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 0 = (40960/32919:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 7≤30000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 2 = (128000/127029:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 199≤30000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 4 = (80000/79983:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 4999≤30000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^3*5^6-1)=true := by decide +kernel
    have parity : Odd (3+6:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^6-1)=124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬124999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 124999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3124999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3124999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_4 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 j =
      (640000000000000000/625597395980689899:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 1 = (320/313:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 79≤30000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 3 = (128000/127923:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1999≤30000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 5 = (25000/24999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬49999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 49999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 7 = (625000/624999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1249999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1249999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_5 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 j =
      (1024000000000/973818594189:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 0 = (163840/155811:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 31≤30000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 2 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 4 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^5*5^6-1)=true := by decide +kernel
    have parity : Odd (5+6:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^6-1)=499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬499999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 499999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12499999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12499999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_6 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 j =
      (250000000000/249997400001:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 1 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 3 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 5 = (100000/99999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have eq : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have eq : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬4999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_7 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 j =
      (1280000000/1269208269:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 0 = (32000/31731:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 127≤30000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 2 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 4 = (40000/39999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬79999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 79999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^7*5^6-1)=true := by decide +kernel
    have parity : Odd (7+6:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^6-1)=1999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 7 8 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬49999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_8 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 j =
      (655360000000000000/654442298445763611:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 1 = (163840/163611:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1279≤30000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 3 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^8*5^3-1)=true := by decide +kernel
    have parity : Odd (8+3:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^3-1)=31999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 5 = (400000/399999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬19999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_9 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 j =
      (12800000000000/12798899872011:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 0 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 2 = (128000/127989:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 12799≤30000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 4 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^9*5^4-1)=true := by decide +kernel
    have parity : Odd (9+4:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^4-1)=319999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬319999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 319999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬7999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_10 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 j =
      (2560000000000/2559479936013:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 1 = (64000/63987:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 5119≤30000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 3 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^10*5^3-1)=true := by decide +kernel
    have parity : Odd (10+3:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^3-1)=127999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬127999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 127999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 5 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^10*5^5-1)=true := by decide +kernel
    have parity : Odd (10+5:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^5-1)=3199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3199999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬79999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_11 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 j =
      (163840000000000000000/163833589350816025599:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 0 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 2 = (25600/25599:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 4 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^11*5^4-1)=true := by decide +kernel
    have parity : Odd (11+4:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^4-1)=1279999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1279999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1279999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_12 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 j =
      (29360128000000000/29358370331153919:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 1 = (17920/17919:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 20479≤30000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 3 = (256000/255999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^12*5^3-1)=true := by decide +kernel
    have parity : Odd (12+3:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^3-1)=511999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬511999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 511999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 7 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬319999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_13 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 j =
      (26843545600000000000/26838455656873123809:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 0 = (163840/163809:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 8191≤30000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 2 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^13*5^2-1)=true := by decide +kernel
    have parity : Odd (13+2:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^2-1)=204799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5119999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬127999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 13 8 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_14 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 j =
      (1073741824000000000/1073714519107624959:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 1 = (40960/40959:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 3 = (1024000/1023999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬2047999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 2047999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 7 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1279999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_15 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 j =
      (26843545600000000000000/26843477438372106649599:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 0 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^15*5^0-1)=true := by decide +kernel
    have parity : Odd (15+0:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^0-1)=32767 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬32767≤30000 := by decide
    have allowed : permittedParent 1 ∅ 32767 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 2 = (409600/409599:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^15*5^2-1)=true := by decide +kernel
    have parity : Odd (15+2:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^2-1)=819199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬819199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 819199 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬20479999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬511999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_16 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 1 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^16*5^1-1)=true := by decide +kernel
    have parity : Odd (16+1:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^1-1)=327679 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬327679≤30000 := by decide
    have allowed : permittedParent 1 ∅ 327679 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬8191999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5119999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_17 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 j =
      (562949953421312000000000000000/562941019322842226691042495693:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 0 = (65536/65535:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬131071≤30000 := by decide
    have allowed : permittedParent 1 ∅ 131071 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3276799≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3276799 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 4 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬2047999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_18 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 j =
      (2748779069440000000000000/2748774868156688794255359:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 1 = (655360/655359:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1310719≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1310719 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 3 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬32767999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬819199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬20479999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_19 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 j =
      (42949672960000/42949508857857:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 0 = (262144/262143:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬524287≤30000 := by decide
    have allowed : permittedParent 1 ∅ 524287 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 2 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬13107199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬327679999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 6 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬8191999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 19 8 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem odd_four_high_root_20 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 1 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5242879≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 3 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬131071999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 5 = (1:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3276799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFourHighKeep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourHighKeep oddFourHighRows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private theorem highRowsChecked :
    directedProfileOK oddFourHighSpecial (fun _ => oddFourHighGate) oddFourHighRows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFourHighRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true odd_four_high_row_0
  · exact decide_eq_true odd_four_high_row_1
  · exact decide_eq_true odd_four_high_row_2
  · exact decide_eq_true odd_four_high_row_3
  · exact decide_eq_true odd_four_high_row_4
  · exact decide_eq_true odd_four_high_row_5
  · exact decide_eq_true odd_four_high_row_6
  · exact decide_eq_true odd_four_high_row_7
  · exact decide_eq_true odd_four_high_row_8
  · exact decide_eq_true odd_four_high_row_9
  · exact decide_eq_true odd_four_high_row_10
  · exact decide_eq_true odd_four_high_row_11
  · exact decide_eq_true odd_four_high_row_12
  · exact decide_eq_true odd_four_high_row_13
  · exact decide_eq_true odd_four_high_row_14
  · exact decide_eq_true odd_four_high_row_15
  · exact decide_eq_true odd_four_high_row_16
  · exact decide_eq_true odd_four_high_row_17
  · exact decide_eq_true odd_four_high_row_18
  · exact decide_eq_true odd_four_high_row_19
  · exact decide_eq_true odd_four_high_row_20
  · exact decide_eq_true odd_four_high_row_21
  · exact decide_eq_true odd_four_high_row_22
  · exact decide_eq_true odd_four_high_row_23
  · exact decide_eq_true odd_four_high_row_24
  · exact decide_eq_true odd_four_high_row_25
  · exact decide_eq_true odd_four_high_row_26
  · exact decide_eq_true odd_four_high_row_27
  · exact decide_eq_true odd_four_high_row_28
  · exact decide_eq_true odd_four_high_row_29
  · exact decide_eq_true odd_four_high_row_30
  · exact decide_eq_true odd_four_high_row_31
  · exact decide_eq_true odd_four_high_row_32
  · exact decide_eq_true odd_four_high_row_33
  · exact decide_eq_true odd_four_high_row_34
  · exact decide_eq_true odd_four_high_row_35
  · exact decide_eq_true odd_four_high_row_36
  · exact decide_eq_true odd_four_high_row_37
  · exact decide_eq_true odd_four_high_row_38
  · exact decide_eq_true odd_four_high_row_39
  · exact decide_eq_true odd_four_high_row_40
  · exact decide_eq_true odd_four_high_row_41
  · exact decide_eq_true odd_four_high_row_42
  · exact decide_eq_true odd_four_high_row_43

private theorem highRootRow (i : Fin 20) :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows (i.val+1) j =
      oddFourHighRootCaps[i.val]! := by
  fin_cases i
  · exact odd_four_high_root_1
  · exact odd_four_high_root_2
  · exact odd_four_high_root_3
  · exact odd_four_high_root_4
  · exact odd_four_high_root_5
  · exact odd_four_high_root_6
  · exact odd_four_high_root_7
  · exact odd_four_high_root_8
  · exact odd_four_high_root_9
  · exact odd_four_high_root_10
  · exact odd_four_high_root_11
  · exact odd_four_high_root_12
  · exact odd_four_high_root_13
  · exact odd_four_high_root_14
  · exact odd_four_high_root_15
  · exact odd_four_high_root_16
  · exact odd_four_high_root_17
  · exact odd_four_high_root_18
  · exact odd_four_high_root_19
  · exact odd_four_high_root_20

private theorem highRootRectangle :
    directedRootRectangle oddFourHighKeep oddFourHighRows =
      ∏ i ∈ Finset.Icc (1:ℕ) 20, oddFourHighRootCaps[i-1]! := by
  unfold directedRootRectangle
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := highRootRow ⟨i-1,by omega⟩
  change (∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourHighKeep oddFourHighRows (i-1+1) j) =
    oddFourHighRootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem five_odd_four_high_a_le_nineteen {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (e_min : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → 102793≤p) : a≤19 := by
  by_contra! tooLarge
  have highCap : (102794/102792:ℚ)≤profileWeight oddFourHighRows 499 := by decide +kernel
  have slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight oddFourHighRows s.2≤profileWeight oddFourHighRows s.1 := by
    decide +kernel
  have gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFourHighRows 3)*
      directedRootRectangle oddFourHighKeep oddFourHighRows/(1-directedRootTailLoss)) < 2 := by
    rw [highRootRectangle]
    decide +kernel
  exact five_odd_four_high_excludes highRowsChecked highCap slotCap gap
    prime balance odd no2mod3 (by omega) e_min core no313 floor499

end OddFourHighProof

set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  refine ⟨19,?_⟩
  intro n
  dsimp only
  intro hn repeated odd _adiv _a14 emin _level no2mod3 mandatory _small no313 _blockedE _exterior h499
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 (n.factorization 5)) balance
  obtain ⟨r,hr,k,eq,_mod6,big⟩ := h499
  have fixed : 499∣r+1 := ⟨k,eq⟩
  have floor (p : ℕ) (hp : p∈P) (div : 499∣p+1) : 102793≤p := by
    have same := unique 499 (by decide) (by decide) (by decide) p hp r hr div fixed
    omega
  exact OddFourHighProof.five_odd_four_high_a_le_nineteen prime balance odd no2mod3 (by omega) mandatory no313 floor
