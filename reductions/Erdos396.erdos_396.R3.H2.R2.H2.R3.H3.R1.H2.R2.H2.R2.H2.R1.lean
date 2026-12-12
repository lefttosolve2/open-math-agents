import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R2

/-!
The self-dividing runs argument of Ben Carman (Erdos389396/Erdos396.lean) and
@muhuuh (Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1)
uses a long interval to find a simultaneous factorial congruence. Here the
large-prime tests need only L = (k+1)(k+2) consecutive arguments. Each small
prime is tested separately at multiples of its own power q immediately before
or inside that interval. There are at most two such multiples since q ≥ L:
p*q > 2^k L and p ≤ k+1 ≤ 2^k. These multiples need not coincide.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R2_H2_R1

open Finset

/-- Removing a term of maximal p-adic order leaves a p-part bounded by 2^k.
Indeed the other valuations are bounded by those of the distances from the
removed term, whose product divides k!. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → ∃ i ≤ k,
    p ^ ((n.descFactorial (k + 1)).factorization p) ≤ 2 ^ k * p ^ padicValNat p (n - i)

/-- A short interval passing the large-prime tests and the separate small-prime
multiple tests. The latter ask only for the indicated power, even if the
multiple is divisible by a higher power. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ a : ℕ,
    let L := (k + 1) * (k + 2)
    (∀ m : ℕ, a < m → m ≤ a + L → ∀ p : ℕ, p.Prime → k + 1 < p →
      m.factorization p ≤ m.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      let e := Nat.log p (2 ^ k * L)
      ∀ x : ℕ, x ≤ a + L → a < x + p ^ e → p ^ e ∣ x →
        e ≤ x.centralBinom.factorization p)

/-- A carry at a multiple of p^e persists throughout its entire p^e-block. -/
lemma transfer {p e x n : ℕ} (hp : p.Prime) (hx : p ^ e ∣ x)
    (hle : x ≤ n) (hlt : n < x + p ^ e) :
    x.centralBinom.factorization p ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hb : Nat.log p (2 * x) < 2 * n + 1 := by
    have := Nat.log_le_self p (2 * x)
    omega
  change ((2 * x).choose x).factorization p ≤ _
  rw [Nat.factorization_choose hp (show x ≤ 2 * x by omega) hb,
    show 2 * x - x = x by omega]
  apply card_le_card
  intro j hj
  obtain ⟨hmem, hc⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hmem, ?_⟩
  have hq : 0 < p ^ j := pow_pos hp.pos _
  have hej : e ≤ j := by
    by_contra! h
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_of_le_of_pow_dvd h.le hx)] at hc
    omega
  have hd : p ^ e ∣ p ^ j := pow_dvd_pow p hej
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt x hq))
    (Nat.dvd_sub hd ((Nat.dvd_mod_iff hd).mpr hx))
  have hmod : n % p ^ j = x % p ^ j + (n - x) := by
    have hr : x % p ^ j + (n - x) < p ^ j := by
      have := Nat.mod_lt x hq
      omega
    calc
      _ = (x + (n - x)) % p ^ j := by rw [Nat.add_sub_of_le hle]
      _ = _ := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hr]
  omega

/-- For each prime at most one of the disjoint windows can contain a term
whose p-part exceeds the length of the entire interval. -/
lemma window (a k : ℕ) :
    ∃ n : ℕ, a + k < n ∧ n ≤ a + (k + 1) * (k + 2) ∧
      ∀ p : ℕ, p.Prime → p ≤ k + 1 → ∀ i ≤ k,
        p ^ padicValNat p (n - i) ≤ (k + 1) * (k + 2) := by
  let L := (k + 1) * (k + 2)
  let b := fun j : ℕ => a + (k + 1) * (j + 1)
  have bounds (j : ℕ) (hj : j < k + 2) : a + k < b j ∧ b j ≤ a + L := by
    have h := Nat.mul_le_mul_left (k + 1) (show j + 1 ≤ k + 2 by omega)
    dsimp [b, L]
    rw [Nat.mul_add, Nat.mul_one] at h ⊢
    omega
  by_contra! h
  have bad (j : ℕ) (hj : j < k + 2) : ∃ p : ℕ, p.Prime ∧ p ≤ k + 1 ∧
      ∃ i ≤ k, L < p ^ padicValNat p (b j - i) :=
    h (b j) (bounds j hj).1 (bounds j hj).2
  choose! f hf using bad
  have maps : Set.MapsTo f ↑(range (k + 2)) ↑(Icc 1 (k + 1)) := by
    intro j hj
    obtain ⟨hp, hs, _⟩ := hf j (mem_range.mp hj)
    exact mem_Icc.mpr ⟨hp.pos, hs⟩
  obtain ⟨u, hu, v, hv, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp [Nat.card_Icc]) maps
  have conflict (i j : ℕ) (hi : i < k + 2) (hj : j < k + 2)
      (hij : i < j) (he : f i = f j) : False := by
    obtain ⟨_, _, r, hr, hr'⟩ := hf i hi
    obtain ⟨_, _, s, hs, hs'⟩ := hf j hj
    rw [← he] at hs'
    have sep : b i + (k + 1) ≤ b j := by
      unfold b
      rw [Nat.add_assoc, ← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)) _
    have hi' := (bounds i hi).1
    have hj' := (bounds j hj).2
    let d := min (padicValNat (f i) (b i - r)) (padicValNat (f i) (b j - s))
    have hd : L < f i ^ d := by
      dsimp [d]
      rcases min_choice (padicValNat (f i) (b i - r)) (padicValNat (f i) (b j - s)) with h' | h'
      · rwa [h']
      · rwa [h']
    have hd₁ : f i ^ d ∣ b i - r := Nat.pow_dvd_of_le_of_pow_dvd (min_le_left _ _) pow_padicValNat_dvd
    have hd₂ : f i ^ d ∣ b j - s := Nat.pow_dvd_of_le_of_pow_dvd (min_le_right _ _) pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega : 0 < (b j - s) - (b i - r)) (Nat.dvd_sub hd₂ hd₁)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact conflict u v (mem_range.mp hu) (mem_range.mp hv) hlt heq
  · exact conflict v u (mem_range.mp hv) (mem_range.mp hu) hgt heq.symm

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R2.H2 := by
  intro bound starts K
  obtain ⟨k, hk, a, hlarge, hsmall⟩ := starts K
  obtain ⟨n, hlo, hhi, hgood⟩ := window a k
  refine ⟨k, hk, n, by omega, ?_, ?_⟩
  · intro p hp hs
    let e := Nat.log p (2 ^ k * ((k + 1) * (k + 2)))
    let x := p ^ e * (n / p ^ e)
    have hx : p ^ e ∣ x := dvd_mul_right _ _
    have hm : n % p ^ e + x = n := Nat.mod_add_div _ _
    have hxle : x ≤ n := (Nat.le_add_left _ _).trans hm.le
    have hxlt : n < x + p ^ e := by
      calc
        n = n % p ^ e + x := hm.symm
        _ < p ^ e + x := Nat.add_lt_add_right (Nat.mod_lt n (pow_pos hp.pos e)) _
        _ = _ := Nat.add_comm _ _
    obtain ⟨i, hi, hbound⟩ := bound k n p (by omega) hp
    have he : (n.descFactorial (k + 1)).factorization p ≤ e :=
      Nat.le_log_of_pow_le hp.one_lt (hbound.trans (Nat.mul_le_mul_left _ (hgood p hp hs i hi)))
    have ha : a < n := by omega
    exact he.trans ((hsmall p hp hs x (hxle.trans hhi) (ha.trans hxlt) hx).trans
      (transfer hp hx hxle hxlt))
  · intro p hp hbig i hi
    by_cases hd : p ∣ n - i
    · have hx : p ^ 1 ∣ n - i := by simpa using hd
      have h := hlarge (n - i) (by omega) (by omega) p hp hbig
      rw [Nat.factorization_def _ hp] at h
      exact h.trans (transfer hp hx (by omega) (by rw [pow_one]; omega))
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R2_H2_R1
