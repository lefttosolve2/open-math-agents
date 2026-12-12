import OMAReductions.R_oeis_a325480_R1_H2_R1

-- Credit: @chaselario
-- A prime power exceeding the corresponding part of the least common multiple
-- of all differences can occur at just one position. There are as many positions
-- as available primes, so each term is a divisor of that lcm times one prime power.
-- The masks below certify the possible residues of these products modulo 800.
namespace SmoothProgression

def hit (mask : ℕ → ℕ) (p x : ℕ) : Bool :=
  ((mask p >>> (x % 800)) % 2) == 1

def table (P : List ℕ) (D B : ℕ) (mask : ℕ → ℕ) : Bool :=
  P.all fun p =>
    ((List.range (D+1)).all fun d => D % d != 0 ||
      (List.range 10).all fun k => p^k*d ≤ B || hit mask p (p^k*d)) &&
    ((List.range 800).all fun r => !(hit mask p r) || hit mask p (p*r))

def obstruct (P : List ℕ) (s : ℕ) (mask : ℕ → ℕ) : Bool :=
  (List.range 800).all fun r =>
    !(((List.range s).all fun i => P.any fun p => hit mask p (r + 3*i)) &&
      (P.all fun p => (List.range s).any fun i => hit mask p (r + 3*i)))

def mask4 : ℕ → ℕ
  | 2 => 0x1000000010000000100000001000000000000000100000001000000010000000100000000000000010000000100000001000000010000000000000001000000010000000100000001000000000001000100000001000000010000000100000000
  | 3 => 0x800020a0000004000000804024e0000000000000800020a0000004000000804024e0000000000000800020a0000004000000804024e0000000000000800020a0000004000000804024e0000000000000800020a0000004000000804024e
  | 5 => 0x80000040000020000000000008000004000002000000000000800000400000200000000000080000040000020000000000008000004000002000000000000800000400000200000000000080000040000020000000000008000004000002000000
  | 7 => 0xc0000000000000000000000000004000000000000000000000000000040002000000000000000000000000800000000000400000000000000020000000000000000000080000400000040004000080020400002442ce
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma cert4 : table [2, 3, 5, 7] 18 120 mask4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma block4 : obstruct [2, 3, 5, 7] 4 mask4 = true := by decide +kernel

def mask6 : ℕ → ℕ
  | 2 => 0x1000000010001000100000001000000010000000100000001000000010000000100000001000000010000000100000001000001010000000100000001000000010000000100000001000000010000000100000001000000010000000100000000
  | 3 => 0x1800020a0000004000100804125e0000000000001800020a000010c000100804125e0000000020001800822a0000004000100804125e0000000000005800020a0000004000100814125e0000008000001800060a0000104020104814967e
  | 5 => 0x80000040000020000010000008000004000002000000000000800000400000200000100000080000040000020000000000008000004000002000001000000800000400000200000000000080000040000020000010000008000004000002000000
  | 7 => 0x800000000004c00040000000004000002000101050000000100000000000040000401400020000100400000000000000128000000800004000000000102008600004001000100010000810004018020404140040900224185034d6fe
  | 11 => 0x204081a2a42004c0e4e1204088a1a52005c9a7e0204089a2a42404c0a6e1204080a1a52404c9e5e0204089a2a42404c8e6e1204180a3a52004c1e5e0204089a0a42004c8a6e1204188a3a52405c1a7e0204081a0a42404c8e4e1204188a3a52405c9e7e
  | 13 => 0x1010100010a09810220a4400405000b08c04325e1010100010a89a00220a4c0050d000b08c04325e1012000030a09800a22a4440405400b08c04325e1050000010a0d810220a4400405000b88e14325e1810008410a09800260a4402505020b0cc14b67e
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma cert6 : table [2, 3, 5, 7, 11, 13] 180 350 mask6 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma block6 : obstruct [2, 3, 5, 7, 11, 13] 6 mask6 = true := by decide +kernel

lemma scale {P : List ℕ} {D B : ℕ} {mask : ℕ → ℕ}
    (tab : table P D B mask = true) (dpos : 0 < D) (small : B ≤ 350)
    {p d k : ℕ} (hp : p ∈ P) (prime : p.Prime) (hd : d ∣ D) (large : B < p^k*d) :
    hit mask p (p^k*d) = true := by
  obtain ⟨base, step⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab p hp)
  have init : ∀ e < 10, B < p^e*d → hit mask p (p^e*d) = true := by
    intro e he h
    have a := List.all_eq_true.mp base d (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd dpos hd)))
    have hz := Nat.mod_eq_zero_of_dvd hd
    simp only [hz, bne_self_eq_false, Bool.false_or] at a
    have b := List.all_eq_true.mp a e (List.mem_range.mpr he)
    simpa [h.not_ge] using b
  by_cases h : k < 10
  · exact init k h large
  have hdpos := Nat.pos_of_dvd_of_pos hd dpos
  have power : 2^9 ≤ p^9 := Nat.pow_le_pow_left prime.two_le _
  have start : B < p^9*d := by
    have := Nat.le_mul_of_pos_right (p^9) hdpos
    omega
  have hk : 9 ≤ k := by omega
  clear large h
  induction k, hk using Nat.le_induction with
  | base => exact init 9 (by decide) start
  | succ k _ ih =>
    have t := List.all_eq_true.mp step (p^k*d%800) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : hit mask p (p^k*d%800) = true := by simpa [hit] using ih
    simp only [eq, Bool.not_true, Bool.false_or] at t
    rw [pow_succ', mul_assoc]
    simpa only [hit, Nat.mul_mod_mod] using t

lemma contradiction_mod {P : List ℕ} {D B s : ℕ} {mask : ℕ → ℕ} {m : ℕ}
    (tab : table P D B mask = true) (block : obstruct P s mask = true)
    (dpos : 0 < D) (db : D ≤ B) (small : B ≤ 350)
    (size : P.toFinset.card = s)
    (diff : ∀ j < s, 0 < j → 3*j ∣ D)
    (big : B < m)
    (smooth : ∀ i < s, ∀ p : ℕ, p.Prime → p ∣ m+3*i → p ∈ P) : False := by
  let v (i : Fin s) := m + 3*i.val
  have shared {p : ℕ} {i j : Fin s} (hne : i ≠ j) (hi : p ∣ v i) (hj : p ∣ v j) : p ∣ D := by
    have forward : ∀ a b : Fin s, a < b → p ∣ v a → p ∣ v b → p ∣ D := by
      intro a b hab ha hb
      have := a.isLt
      have := b.isLt
      change a.val < b.val at hab
      have hsub : v b - v a = 3 * (b.val - a.val) := by unfold v; omega
      have hdiv := Nat.dvd_sub hb ha
      rw [hsub] at hdiv
      exact hdiv.trans (diff _ (by omega) (by omega))
    exact (lt_or_gt_of_ne hne).elim (fun h => forward i j h hi hj) (fun h => forward j i h hj hi)
  have witness : ∀ i : Fin s, ∃ p : ↥P.toFinset, ∃ k : ℕ,
      p.val.Prime ∧ p.val^k ∣ v i ∧ ¬ p.val^k ∣ D := by
    intro i
    have bad : ¬v i ∣ D := fun h => by have := Nat.le_of_dvd dpos h; unfold v at this; omega
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at bad
    push Not at bad
    obtain ⟨p,k,pr,h,hn⟩ := bad
    have kp : 0 < k := Nat.pos_of_ne_zero fun hz => hn (by rw [hz, pow_zero]; exact one_dvd _)
    exact ⟨⟨p,List.mem_toFinset.mpr (smooth _ i.isLt p pr ((dvd_pow_self _ kp.ne').trans h))⟩,
      k,pr,h,hn⟩
  choose f e prime divides misses using witness
  have exclusive (i j : Fin s) {p k : ℕ} (eq : p = (f j).val)
      (h : p^k ∣ v i) (bad : ¬p^k ∣ D) : i = j := by
    subst p
    by_contra hne
    rcases le_total k (e j) with hk|hk
    · exact bad (shared hne h ((pow_dvd_pow _ hk).trans (divides j)))
    · exact misses j (shared hne ((pow_dvd_pow _ hk).trans h) (divides j))
  have inj : Function.Injective f := fun i j h =>
    exclusive i j (congrArg Subtype.val h) (divides i) (misses i)
  have surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by rw [Fintype.card_fin, Fintype.card_coe, size]⟩).2
  have residue (i : Fin s) : hit mask (f i).val (m%800 + 3*i.val) = true := by
    have vi : B < v i := by unfold v; omega
    obtain ⟨k,d,hnd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v i ≠ 0 by omega)
      (f i).val (prime i).ne_one
    have hd : d ∣ D := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro q t hq hqt
      by_contra hn
      have ht : 0 < t := Nat.pos_of_ne_zero fun hz => hn (by rw [hz, pow_zero]; exact one_dvd _)
      have hqv : q^t ∣ v i := hqt.trans (by rw [he]; exact dvd_mul_left _ _)
      obtain ⟨j,hj⟩ := surj ⟨q,List.mem_toFinset.mpr
        (smooth _ i.isLt q hq ((dvd_pow_self _ ht.ne').trans hqv))⟩
      have eq : q = (f j).val := (congrArg Subtype.val hj).symm
      have same := exclusive i j eq hqv hn
      subst j
      exact hnd (eq ▸ (dvd_pow_self _ ht.ne').trans hqt)
    rw [he] at vi
    have ok := scale tab dpos small (List.mem_toFinset.mp (f i).property) (prime i) hd vi
    rw [← he] at ok
    simpa only [hit, v, Nat.mod_add_mod] using ok
  have impossible := List.all_eq_true.mp block (m%800) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have cover : ((List.range s).all fun i => P.any fun p => hit mask p (m%800 + 3*i)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let j : Fin s := ⟨i,List.mem_range.mp hi⟩
    exact List.any_eq_true.mpr ⟨(f j).val,List.mem_toFinset.mp (f j).property,residue j⟩
  have used : (P.all fun p => (List.range s).any fun i => hit mask p (m%800 + 3*i)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨i,hi⟩ := surj ⟨p,List.mem_toFinset.mpr hp⟩
    have ok := residue i
    rw [hi] at ok
    exact List.any_eq_true.mpr ⟨i.val,List.mem_range.mpr i.isLt,ok⟩
  simp only [cover, used, Bool.and_self, Bool.not_true, Bool.false_eq_true] at impossible

end SmoothProgression

open SmoothProgression

theorem OMA.solution : OMA.R_oeis_a325480_R1_H2_R1.H2 := by
  intro i m hi _ hs
  rcases hi with rfl|rfl
  · change m ≤ 120
    by_contra! big
    apply contradiction_mod cert4 block4 (by decide) (by decide) (by decide) (by decide) _ big
    · intro j hj q hq hd
      have h := Nat.mem_smoothNumbers'.mp ((hs (3*j) (by omega)).mpr (by omega)) q hq hd
      have chk : ∀ p : Fin 11, p.val.Prime → p.val ∈ [2,3,5,7] := by decide
      exact chk ⟨q,h⟩ hq
    · intro j hj hp
      interval_cases j <;> decide
  · change m ≤ 350
    by_contra! big
    apply contradiction_mod cert6 block6 (by decide) (by decide) (by decide) (by decide) _ big
    · intro j hj q hq hd
      have h := Nat.mem_smoothNumbers'.mp ((hs (3*j) (by omega)).mpr (by omega)) q hq hd
      have chk : ∀ p : Fin 17, p.val.Prime → p.val ∈ [2,3,5,7,11,13] := by decide
      exact chk ⟨q,h⟩ hq
    · intro j hj hp
      interval_cases j <;> decide
