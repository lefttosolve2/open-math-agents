import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Strengthens the normal-Sylow-2 odd-order cubic Haar graph branch
`Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1` by eliminating three infinite
families of odd-order non-abelian groups unconditionally via explicit 8-cycles and 16-cycles:

1. **All odd-order groups of nilpotency class 2** (`a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G`,
   including every group of order `p ^ 3` for every odd prime `p`): an explicit universal
   8-cycle when `b ^ 3 * (b⁻¹ * a⁻¹ * b * a) = 1` and an explicit 16-cycle otherwise.
2. **All odd-order groups where `a`, `b`, or `a⁻¹ * b` lies in an abelian normal subgroup**
   `N ⊴ G`: after Haar-graph symmetry normalizing `a ∈ N`, an explicit 8-cycle when
   `b⁻¹ * a * b = a ^ 2` or `b⁻¹ * a * b = (a ^ 2)⁻¹`, and an explicit 16-cycle otherwise.
3. **All odd-order groups with `a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ (b⁻¹ * a) ^ 3 = 1`** (covering
   the remaining generator orbit of every non-abelian group of order `3 * p` for every prime `p`):
   an explicit universal 16-cycle.

Combining these three theorems with Sylow/p-group classification eliminates all odd orders
`< 55` (including `21 = 3 * 7`, `27 = 3 ^ 3`, `39 = 3 * 13`, and abelian orders `23, 25, 29, 31,
33, 35, 37, 41, 43, 45, 47, 49, 51, 53`), pushing the minimum order bound from `21` to `55`
while ruling out all nilpotent class-2 groups, all abelian-normal generator pairs, and all
order-3 triples in one single-branch reduction.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

private abbrev haarGraph {G : Type*} [Group G] (a b : G) : SimpleGraph (Bool × G) :=
  SimpleGraph.fromRel (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
    (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

private lemma haarGraph_adj_ft {G : Type*} [Group G] {a b x y : G}
    (h : y = x ∨ y = a * x ∨ y = b * x) :
    (haarGraph a b).Adj (false, x) (true, y) := by
  simp only [haarGraph, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, Bool.false_eq_true,
    false_and, not_false_eq_true, true_and]
  exact Or.inl h

private lemma haarGraph_adj_tf {G : Type*} [Group G] {a b x y : G}
    (h : y = x ∨ y = a * x ∨ y = b * x) :
    (haarGraph a b).Adj (true, y) (false, x) :=
  (haarGraph_adj_ft h).symm

private lemma injective_of_lt {m : ℕ} {α : Type*} {f : Fin m → α}
    (h : ∀ i j : Fin m, i < j → f i ≠ f j) : Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h i j hlt hij).elim
  · rfl
  · exact (h j i hgt hij.symm).elim

private lemma cycleGraph_adj_mod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n)
    (hadj : (cycleGraph n).Adj u v) :
    (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  rcases n with _ | _ | n
  · omega
  · omega
  · rw [SimpleGraph.cycleGraph_adj] at hadj
    have hstep : ∀ a b : Fin (n + 2), b - a = 1 → (a.val + 1) % (n + 2) = b.val := by
      intro a b h
      have h1 : (b - a).val = 1 := by
        rw [h]; change 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_sub] at h1
      have hadd : (a.val + 1) % (n + 2) = (a.val + ((n + 2 - a.val) + b.val) % (n + 2)) % (n + 2) := by
        rw [h1]
      rw [Nat.add_mod_mod] at hadd
      have hsimp : a.val + (n + 2 - a.val + b.val) = b.val + (n + 2) := by omega
      rw [hsimp, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt] at hadd
      exact hadd
    rcases hadj with h | h
    · exact Or.inr (hstep v u h)
    · exact Or.inl (hstep u v h)

/-- Construct an embedding of `cycleGraph (2 * m)` (`m ≥ 2`) into `haarGraph a b`
from injective lists of `m` false-side and `m` true-side vertices with cyclic adjacencies. -/
private lemma cycleGraph_copy_of_bipartite {G : Type*} [Group G] {a b : G} {m : ℕ}
    (hm : 2 ≤ m) (F T : Fin m → G)
    (hF : Function.Injective F) (hT : Function.Injective T)
    (hstep : ∀ i : Fin m, (haarGraph a b).Adj (false, F i) (true, T i))
    (hnext : ∀ i : Fin m,
      (haarGraph a b).Adj (true, T i) (false, F ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * m) ⊑ haarGraph a b := by
  let φ : Fin (2 * m) → Bool × G := fun k =>
    if k.val % 2 = 0 then (false, F ⟨k.val / 2, by omega⟩)
    else (true, T ⟨k.val / 2, by omega⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    dsimp only [φ] at huv
    split_ifs at huv with hu hv hv
    · have h1 := hF (Prod.mk.inj huv).2
      have h2 : u.val / 2 = v.val / 2 := congrArg Fin.val h1
      exact Fin.ext (by omega)
    · simp at huv
    · simp at huv
    · have h1 := hT (Prod.mk.inj huv).2
      have h2 : u.val / 2 = v.val / 2 := congrArg Fin.val h1
      exact Fin.ext (by omega)
  have hφ_succ : ∀ u v : Fin (2 * m), (u.val + 1) % (2 * m) = v.val →
      (haarGraph a b).Adj (φ u) (φ v) := by
    intro u v huv
    dsimp only [φ]
    by_cases he : u.val % 2 = 0
    · have hv_eq : v.val = u.val + 1 := by
        have hlt : u.val + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt] at huv; exact huv.symm
      have hv_odd : v.val % 2 ≠ 0 := by omega
      rw [if_pos he, if_neg hv_odd]
      have hidx : (⟨v.val / 2, by omega⟩ : Fin m) = ⟨u.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hstep ⟨u.val / 2, by omega⟩
    · have hv_even : v.val % 2 = 0 := by
        by_cases hlt : u.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt] at huv; omega
        · have : u.val + 1 = 2 * m := by omega
          rw [this, Nat.mod_self] at huv; omega
      rw [if_neg he, if_pos hv_even]
      have hidx : (⟨v.val / 2, by omega⟩ : Fin m) =
          ⟨(u.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp only
        by_cases hlt : u.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt] at huv
          have h1 : u.val / 2 + 1 < m := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
        · have h1 : u.val + 1 = 2 * m := by omega
          rw [h1, Nat.mod_self] at huv
          have h2 : u.val / 2 + 1 = m := by omega
          rw [h2, Nat.mod_self]; omega
      rw [hidx]
      exact hnext ⟨u.val / 2, by omega⟩
  have hφ_adj : ∀ {u v : Fin (2 * m)}, (cycleGraph (2 * m)).Adj u v →
      (haarGraph a b).Adj (φ u) (φ v) := by
    intro u v hadj
    rcases cycleGraph_adj_mod (by omega) u v hadj with h | h
    · exact hφ_succ u v h
    · exact (hφ_succ v u h).symm
  exact ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

/- ### Section 1: Elementary odd-order group helpers -/

private lemma odd_pow_two_gen {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) (x : G) :
    ∃ r : ℕ, (x ^ 2) ^ r = x := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k + 1, ?_⟩
  rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← hk,
      Nat.card_eq_fintype_card, pow_card_eq_one, one_mul]

private lemma odd_sq_eq_one_iff {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {x : G} : x ^ 2 = 1 ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := odd_pow_two_gen hodd x
    rw [← hr, h, one_pow]
  · intro h; simp [h]

private lemma odd_commute_of_sq_commute {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {x y : G} (h : x ^ 2 * y = y * x ^ 2) : x * y = y * x := by
  obtain ⟨r, hr⟩ := odd_pow_two_gen hodd x
  have hcomm : Commute (x ^ 2) y := h
  rw [← hr]
  exact hcomm.pow_left r

private lemma odd_conj_inv_impossible {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {a b : G} (hnc : a * b ≠ b * a) :
    b⁻¹ * a * b ≠ a⁻¹ := by
  intro h
  have hsq : b ^ 2 * a = a * b ^ 2 := by
    have h1 : a * b = b * a⁻¹ := by
      calc a * b = b * (b⁻¹ * a * b) := by group
        _ = b * a⁻¹ := by rw [h]
    have h2 : a⁻¹ * b = b * a := by
      have hinv := congrArg Inv.inv h
      simp only [mul_inv_rev, inv_inv] at hinv
      calc a⁻¹ * b = b * (b⁻¹ * (a⁻¹ * b)) := by group
        _ = b * a := by rw [hinv]
    calc b ^ 2 * a = b * (b * a) := by rw [sq, mul_assoc]
      _ = b * (a⁻¹ * b) := by rw [← h2]
      _ = (b * a⁻¹) * b := by rw [mul_assoc]
      _ = (a * b) * b := by rw [← h1]
      _ = a * b ^ 2 := by rw [sq, mul_assoc]
  exact hnc (odd_commute_of_sq_commute hodd hsq).symm

/- ### Section 2: Theorem 1 — All odd-order groups of nilpotency class 2 -/

private def class2FC4 (i : Fin 4) : ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0, 0) | 1 => (0, -1, 0) | 2 => (0, -2, 0) | _ => (1, -3, -1)

private def class2TC4 (i : Fin 4) : ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0, 0) | 1 => (0, -1, 0) | 2 => (1, -2, 0) | _ => (1, -3, -1)

private def class2FC8 (i : Fin 8) : ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0, 0) | 1 => (0, -1, 0) | 2 => (0, -2, 0) | 3 => (1, -3, -1)
  | 4 => (0, -3, -1) | 5 => (0, -2, -1) | 6 => (0, -1, -1) | _ => (1, -1, -1)

private def class2TC8 (i : Fin 8) : ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0, 0) | 1 => (0, -1, 0) | 2 => (1, -2, 0) | 3 => (1, -3, -1)
  | 4 => (0, -2, -1) | 5 => (0, -1, -1) | 6 => (1, -1, -1) | _ => (1, 0, 0)

private def class2PairOk4 (p q : ℤ × ℤ × ℤ) : Bool :=
  (p.1 != q.1) ||
  (p.2.1 - q.2.1 == 1 || p.2.1 - q.2.1 == -1 || p.2.1 - q.2.1 == 2 || p.2.1 - q.2.1 == -2) ||
  (p.2.1 == q.2.1 && (p.2.2 - q.2.2 == 1 || p.2.2 - q.2.2 == -1))

private def class2PairOk (p q : ℤ × ℤ × ℤ) : Bool :=
  class2PairOk4 p q ||
  ((p.2.1 - q.2.1 == 3 && p.2.2 - q.2.2 == 1) || (p.2.1 - q.2.1 == -3 && p.2.2 - q.2.2 == -1))

private lemma class2FC4_ok :
    ∀ i j : Fin 4, i < j → class2PairOk4 (class2FC4 i) (class2FC4 j) = true := by decide +kernel

private lemma class2TC4_ok :
    ∀ i j : Fin 4, i < j → class2PairOk4 (class2TC4 i) (class2TC4 j) = true := by decide +kernel

private lemma class2FC4_x : ∀ i : Fin 4, (class2FC4 i).1 = 0 ∨ (class2FC4 i).1 = 1 := by decide +kernel
private lemma class2TC4_x : ∀ i : Fin 4, (class2TC4 i).1 = 0 ∨ (class2TC4 i).1 = 1 := by decide +kernel

private lemma class2FC8_ok :
    ∀ i j : Fin 8, i < j → class2PairOk (class2FC8 i) (class2FC8 j) = true := by decide +kernel

private lemma class2TC8_ok :
    ∀ i j : Fin 8, i < j → class2PairOk (class2TC8 i) (class2TC8 j) = true := by decide +kernel

private lemma class2FC8_x : ∀ i : Fin 8, (class2FC8 i).1 = 0 ∨ (class2FC8 i).1 = 1 := by decide +kernel
private lemma class2TC8_x : ∀ i : Fin 8, (class2TC8 i).1 = 0 ∨ (class2TC8 i).1 = 1 := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma cycle_of_nilpotent_class2 {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {a b : G}
    (hb1 : b ≠ 1) (hnc : a * b ≠ b * a)
    (hcent : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ haarGraph a b := by
  set c : G := b⁻¹ * a⁻¹ * b * a
  have hba : b * a = a * b * c := by simp only [c]; group
  have hc_cent : c ∈ Subgroup.center G := by
    have h1 : (a * b * a⁻¹ * b⁻¹)⁻¹ ∈ Subgroup.center G := Subgroup.inv_mem _ hcent
    have h2 : (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ := by group
    rw [h2] at h1
    have hconj : (a * b)⁻¹ * (b * a * b⁻¹ * a⁻¹) * (a * b) = c := by simp only [c]; group
    have hcomm_ab := Subgroup.mem_center_iff.mp h1 (a * b)
    have hceq : c = b * a * b⁻¹ * a⁻¹ := by
      rw [← hconj, mul_assoc (a * b)⁻¹, ← hcomm_ab]; group
    rwa [hceq]
  have hca : ∀ g : G, g * c = c * g := fun g => Subgroup.mem_center_iff.mp hc_cent g
  have hca_inv : ∀ g : G, g * c⁻¹ = c⁻¹ * g := fun g =>
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc_cent) g
  have hc_ne1 : c ≠ 1 := by
    intro h; rw [h, mul_one] at hba; exact hnc hba.symm
  have hb2_ne1 : b ^ 2 ≠ 1 := (odd_sq_eq_one_iff hodd).not.mpr hb1
  have h_no_a : ∀ (k m : ℤ), a * b ^ k * c ^ m ≠ 1 := by
    intro k m heq
    have hcm : c ^ (-m) ∈ Subgroup.center G := Subgroup.zpow_mem _ hc_cent (-m)
    have ha_eq : a = b ^ (-k) * c ^ (-m) := by
      have : a * (b ^ k * c ^ m) = 1 := by rwa [← mul_assoc]
      calc a = a * (b ^ k * c ^ m) * (c ^ (-m) * b ^ (-k)) := by group
        _ = 1 * (c ^ (-m) * b ^ (-k)) := by rw [this]
        _ = c ^ (-m) * b ^ (-k) := one_mul _
        _ = b ^ (-k) * c ^ (-m) := (Subgroup.mem_center_iff.mp hcm (b ^ (-k))).symm
    have hcb : b * c ^ (-m) = c ^ (-m) * b := Subgroup.mem_center_iff.mp hcm b
    apply hnc
    rw [ha_eq]
    calc b ^ (-k) * c ^ (-m) * b = b ^ (-k) * (c ^ (-m) * b) := by rw [mul_assoc]
      _ = b ^ (-k) * (b * c ^ (-m)) := by rw [hcb]
      _ = (b ^ (-k) * b) * c ^ (-m) := by rw [← mul_assoc]
      _ = (b * b ^ (-k)) * c ^ (-m) := by
          rw [show b ^ (-k) * b = b * b ^ (-k) by
            simpa [zpow_one] using zpow_mul_comm b (-k) 1]
      _ = b * (b ^ (-k) * c ^ (-m)) := by rw [mul_assoc]
  have h_no_bc : ∀ (k : ℤ) (m : ℤ), k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 →
      b ^ k * c ^ m ≠ 1 := by
    intro k m hk heq
    have hcm : c ^ (-m) ∈ Subgroup.center G := Subgroup.zpow_mem _ hc_cent (-m)
    have hbk : b ^ k ∈ Subgroup.center G := by
      have : b ^ k = c ^ (-m) := by
        calc b ^ k = b ^ k * c ^ m * c ^ (-m) := by group
          _ = 1 * c ^ (-m) := by rw [heq]
          _ = c ^ (-m) := one_mul _
      rwa [this]
    have hb_comm : b * a = a * b := by
      rcases hk with rfl | rfl | rfl | rfl
      · simpa using (Subgroup.mem_center_iff.mp hbk a).symm
      · have h1 := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hbk) a
        simpa using h1.symm
      · have h1 := Subgroup.mem_center_iff.mp hbk a
        exact odd_commute_of_sq_commute hodd (by simpa [sq] using h1.symm)
      · have h1 := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hbk) a
        exact odd_commute_of_sq_commute hodd (by simpa [sq] using h1.symm)
    exact hnc hb_comm.symm
  have hnorm_ne_base : ∀ (x1 y1 z1 x2 y2 z2 : ℤ),
      (x1 = 0 ∨ x1 = 1) → (x2 = 0 ∨ x2 = 1) →
      (x1 ≠ x2 ∨
        (y1 - y2 = 1 ∨ y1 - y2 = -1 ∨ y1 - y2 = 2 ∨ y1 - y2 = -2) ∨
        (y1 = y2 ∧ (z1 - z2 = 1 ∨ z1 - z2 = -1)) ∨
        (((y1 - y2 = 3 ∧ z1 - z2 = 1) ∨ (y1 - y2 = -3 ∧ z1 - z2 = -1)) ∧ b ^ 3 * c ≠ 1)) →
      a ^ x1 * b ^ y1 * c ^ z1 ≠ a ^ x2 * b ^ y2 * c ^ z2 := by
    intro x1 y1 z1 x2 y2 z2 hx1 hx2 hcond heq
    have hcomm_cz : ∀ (z : ℤ) (g : G), g * c ^ z = c ^ z * g := fun z g =>
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hc_cent z) g
    have hbc_step : b ^ y1 * c ^ z1 = b ^ y2 * c ^ z2 →
        b ^ (y1 - y2) * c ^ (z1 - z2) = 1 := fun h => by
      calc b ^ (y1 - y2) * c ^ (z1 - z2)
          = (b ^ y1 * b ^ (-y2)) * (c ^ z1 * c ^ (-z2)) := by
              rw [sub_eq_add_neg, zpow_add, sub_eq_add_neg, zpow_add]
        _ = (b ^ y1 * c ^ z1) * (b ^ (-y2) * c ^ (-z2)) := by
              rw [mul_assoc, ← mul_assoc (b ^ (-y2)) (c ^ z1), hcomm_cz z1 (b ^ (-y2))]; group
        _ = (b ^ y2 * c ^ z2) * (b ^ (-y2) * c ^ (-z2)) := by rw [h]
        _ = (b ^ y2 * b ^ (-y2)) * (c ^ z2 * c ^ (-z2)) := by
              rw [mul_assoc, ← mul_assoc (c ^ z2) (b ^ (-y2)), ← hcomm_cz z2 (b ^ (-y2))]; group
        _ = 1 := by group
    have hfinish_same : b ^ (y1 - y2) * c ^ (z1 - z2) = 1 → x1 = x2 → False := fun hrel hxeq => by
      rcases hcond with hne | hy | ⟨rfl, hz⟩ | ⟨h3, hb3c⟩
      · exact hne hxeq
      · exact h_no_bc (y1 - y2) (z1 - z2) hy hrel
      · simp only [sub_self, zpow_zero, one_mul] at hrel
        rcases hz with h1 | h1 <;> rw [h1] at hrel
        · exact hc_ne1 (by simpa using hrel)
        · exact hc_ne1 (inv_eq_one.mp (by simpa using hrel))
      · rcases h3 with ⟨hy, hz⟩ | ⟨hy, hz⟩
        · rw [hy, hz] at hrel; exact hb3c (by simpa using hrel)
        · rw [hy, hz] at hrel
          have : (b ^ 3 * c)⁻¹ = 1 := by
            calc (b ^ 3 * c)⁻¹ = c⁻¹ * (b ^ 3)⁻¹ := by group
              _ = (b ^ 3)⁻¹ * c⁻¹ := (hca_inv (b ^ 3)⁻¹).symm
              _ = b ^ (-3 : ℤ) * c ^ (-1 : ℤ) := by simp
              _ = 1 := hrel
          exact hb3c (inv_eq_one.mp this)
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · simp only [zpow_zero, one_mul] at heq
      exact hfinish_same (hbc_step heq) rfl
    · simp only [zpow_zero, one_mul, zpow_one] at heq
      apply h_no_a (y2 - y1) (z2 - z1)
      calc a * b ^ (y2 - y1) * c ^ (z2 - z1)
          = (a * b ^ y2 * c ^ z2) * (b ^ (-y1) * c ^ (-z1)) := by
              rw [sub_eq_add_neg, zpow_add, sub_eq_add_neg, zpow_add]
              rw [mul_assoc (a * b ^ y2) (c ^ z2), ← mul_assoc (c ^ z2) (b ^ (-y1)),
                  ← hcomm_cz z2 (b ^ (-y1))]; group
        _ = (b ^ y1 * c ^ z1) * (b ^ (-y1) * c ^ (-z1)) := by rw [← heq]
        _ = (b ^ y1 * b ^ (-y1)) * (c ^ z1 * c ^ (-z1)) := by
              rw [mul_assoc, ← mul_assoc (c ^ z1) (b ^ (-y1)), ← hcomm_cz z1 (b ^ (-y1))]; group
        _ = 1 := by group
    · simp only [zpow_zero, one_mul, zpow_one] at heq
      apply h_no_a (y1 - y2) (z1 - z2)
      calc a * b ^ (y1 - y2) * c ^ (z1 - z2)
          = (a * b ^ y1 * c ^ z1) * (b ^ (-y2) * c ^ (-z2)) := by
              rw [sub_eq_add_neg, zpow_add, sub_eq_add_neg, zpow_add]
              rw [mul_assoc (a * b ^ y1) (c ^ z1), ← mul_assoc (c ^ z1) (b ^ (-y2)),
                  ← hcomm_cz z1 (b ^ (-y2))]; group
        _ = (b ^ y2 * c ^ z2) * (b ^ (-y2) * c ^ (-z2)) := by rw [heq]
        _ = (b ^ y2 * b ^ (-y2)) * (c ^ z2 * c ^ (-z2)) := by
              rw [mul_assoc, ← mul_assoc (c ^ z2) (b ^ (-y2)), ← hcomm_cz z2 (b ^ (-y2))]; group
        _ = 1 := by group
    · simp only [zpow_one, mul_assoc] at heq
      exact hfinish_same (hbc_step (mul_left_cancel heq)) rfl
  by_cases hb3c : b ^ 3 * c = 1
  · -- Case 1: b^3 * c = 1 => Explicit 8-cycle!
    refine ⟨3, by omega, ?_⟩
    rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
    let F : Fin 4 → G := fun i => a ^ (class2FC4 i).1 * b ^ (class2FC4 i).2.1 * c ^ (class2FC4 i).2.2
    let T : Fin 4 → G := fun i => a ^ (class2TC4 i).1 * b ^ (class2TC4 i).2.1 * c ^ (class2TC4 i).2.2
    have hok4 : ∀ p q : ℤ × ℤ × ℤ, class2PairOk4 p q = true →
        p.1 ≠ q.1 ∨
        (p.2.1 - q.2.1 = 1 ∨ p.2.1 - q.2.1 = -1 ∨ p.2.1 - q.2.1 = 2 ∨ p.2.1 - q.2.1 = -2) ∨
        (p.2.1 = q.2.1 ∧ (p.2.2 - q.2.2 = 1 ∨ p.2.2 - q.2.2 = -1)) ∨
        (((p.2.1 - q.2.1 = 3 ∧ p.2.2 - q.2.2 = 1) ∨
          (p.2.1 - q.2.1 = -3 ∧ p.2.2 - q.2.2 = -1)) ∧ b ^ 3 * c ≠ 1) := by
      intro p q h
      simp only [class2PairOk4, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      tauto
    have hF : Function.Injective F := injective_of_lt fun i j hij heq =>
      hnorm_ne_base _ _ _ _ _ _ (class2FC4_x i) (class2FC4_x j) (hok4 _ _ (class2FC4_ok i j hij)) heq
    have hT : Function.Injective T := injective_of_lt fun i j hij heq =>
      hnorm_ne_base _ _ _ _ _ _ (class2TC4_x i) (class2TC4_x j) (hok4 _ _ (class2TC4_ok i j hij)) heq
    refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
    · intro i
      fin_cases i <;> apply haarGraph_adj_ft <;> dsimp [F, T, class2FC4, class2TC4]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by group))
      · exact Or.inl rfl
    · intro i
      fin_cases i <;> apply haarGraph_adj_tf <;> dsimp [F, T, class2FC4, class2TC4]
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inr (by
          have hb2i : b ^ (-2 : ℤ) = (b ^ (2 : ℕ))⁻¹ := by group
          have hb3i : b ^ (-3 : ℤ) = (b ^ (3 : ℕ))⁻¹ := by group
          simp only [zpow_one, zpow_zero, mul_one, hb2i, hb3i, zpow_neg]
          calc a * (b ^ 2)⁻¹ = (a * b) * ((b ^ 3)⁻¹ * c) * c⁻¹ := by group
            _ = (a * b * c) * (b ^ 3)⁻¹ * c⁻¹ := by rw [hca (b ^ 3)⁻¹]; group
            _ = (b * a) * (b ^ 3)⁻¹ * c⁻¹ := by rw [← hba]
            _ = b * (a * (b ^ 3)⁻¹ * c⁻¹) := by group))
      · exact Or.inr (Or.inl (by
          have hb3i : b ^ (-3 : ℤ) = (b ^ (3 : ℕ))⁻¹ := by group
          simp only [zpow_one, zpow_zero, one_mul, mul_one, hb3i, zpow_neg]
          have : (b ^ 3)⁻¹ * c⁻¹ = 1 := by
            calc (b ^ 3)⁻¹ * c⁻¹ = (c * b ^ 3)⁻¹ := by group
              _ = (b ^ 3 * c)⁻¹ := by rw [hca (b ^ 3)]
              _ = 1 := by rw [hb3c, inv_one]
          rw [mul_assoc, this, mul_one]))
  · -- Case 2: b^3 * c ≠ 1 => Explicit 16-cycle!
    refine ⟨4, by omega, ?_⟩
    rw [show (2 : ℕ) ^ 4 = 2 * 8 by norm_num]
    let F : Fin 8 → G := fun i => a ^ (class2FC8 i).1 * b ^ (class2FC8 i).2.1 * c ^ (class2FC8 i).2.2
    let T : Fin 8 → G := fun i => a ^ (class2TC8 i).1 * b ^ (class2TC8 i).2.1 * c ^ (class2TC8 i).2.2
    have hok_to_prop : ∀ p q : ℤ × ℤ × ℤ, class2PairOk p q = true →
        p.1 ≠ q.1 ∨
        (p.2.1 - q.2.1 = 1 ∨ p.2.1 - q.2.1 = -1 ∨ p.2.1 - q.2.1 = 2 ∨ p.2.1 - q.2.1 = -2) ∨
        (p.2.1 = q.2.1 ∧ (p.2.2 - q.2.2 = 1 ∨ p.2.2 - q.2.2 = -1)) ∨
        (((p.2.1 - q.2.1 = 3 ∧ p.2.2 - q.2.2 = 1) ∨
          (p.2.1 - q.2.1 = -3 ∧ p.2.2 - q.2.2 = -1)) ∧ b ^ 3 * c ≠ 1) := by
      intro p q h
      simp only [class2PairOk, class2PairOk4, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      tauto
    have hF : Function.Injective F := injective_of_lt fun i j hij heq =>
      hnorm_ne_base _ _ _ _ _ _ (class2FC8_x i) (class2FC8_x j)
        (hok_to_prop _ _ (class2FC8_ok i j hij)) heq
    have hT : Function.Injective T := injective_of_lt fun i j hij heq =>
      hnorm_ne_base _ _ _ _ _ _ (class2TC8_x i) (class2TC8_x j)
        (hok_to_prop _ _ (class2TC8_ok i j hij)) heq
    refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
    · intro i
      fin_cases i <;> apply haarGraph_adj_ft <;> dsimp [F, T, class2FC8, class2TC8]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by group))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inl (by group))
      · exact Or.inr (Or.inr (by
          simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
          calc a = (a * b) * (b⁻¹ * c) * c⁻¹ := by group
            _ = (a * b * c) * b⁻¹ * c⁻¹ := by rw [hca b⁻¹]; group
            _ = (b * a) * b⁻¹ * c⁻¹ := by rw [← hba]
            _ = b * (a * b⁻¹ * c⁻¹) := by group))
    · intro i
      fin_cases i <;> apply haarGraph_adj_tf <;> dsimp [F, T, class2FC8, class2TC8]
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inr (by group))
      · exact Or.inr (Or.inr (by
          have hb2i : b ^ (-2 : ℤ) = (b ^ (2 : ℕ))⁻¹ := by group
          have hb3i : b ^ (-3 : ℤ) = (b ^ (3 : ℕ))⁻¹ := by group
          simp only [zpow_one, zpow_zero, mul_one, hb2i, hb3i, zpow_neg]
          calc a * (b ^ 2)⁻¹ = (a * b) * ((b ^ 3)⁻¹ * c) * c⁻¹ := by group
            _ = (a * b * c) * (b ^ 3)⁻¹ * c⁻¹ := by rw [hca (b ^ 3)⁻¹]; group
            _ = (b * a) * (b ^ 3)⁻¹ * c⁻¹ := by rw [← hba]
            _ = b * (a * (b ^ 3)⁻¹ * c⁻¹) := by group))
      · exact Or.inr (Or.inl (by group))
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by group))

/- ### Section 3: Theorem 2 — Abelian normal subgroup containing `a`, `b`, or `a⁻¹ * b` -/

private lemma haarGraph_symm_swap {G : Type*} [Group G] (a b : G) :
    haarGraph a b = haarGraph b a := by
  ext u v
  simp only [haarGraph, SimpleGraph.fromRel_adj]
  tauto

private def haarGraph_shift_left {G : Type*} [Group G] (a b : G) :
    haarGraph (a⁻¹ * b) a⁻¹ ≃g haarGraph a b where
  toEquiv :=
    { toFun := fun u => if u.1 then (true, a * u.2) else (false, u.2)
      invFun := fun u => if u.1 then (true, a⁻¹ * u.2) else (false, u.2)
      left_inv := fun ⟨fl, g⟩ => by cases fl <;> simp
      right_inv := fun ⟨fl, g⟩ => by cases fl <;> simp }
  map_rel_iff' := by
    intro ⟨f1, g1⟩ ⟨f2, g2⟩
    have hiff : ∀ x y : G,
        (a * y = x ∨ a * y = a * x ∨ a * y = b * x) ↔
        (y = x ∨ y = a⁻¹ * b * x ∨ y = a⁻¹ * x) := fun x y => by
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (by calc y = a⁻¹ * (a * y) := by group
            _ = a⁻¹ * x := by rw [h]))
        · exact Or.inl (mul_left_cancel h)
        · exact Or.inr (Or.inl (by calc y = a⁻¹ * (a * y) := by group
            _ = a⁻¹ * (b * x) := by rw [h]
            _ = a⁻¹ * b * x := by group))
      · rintro (h | h | h)
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (by rw [h]; group))
        · exact Or.inl (by rw [h]; group)
    cases f1 <;> cases f2 <;>
      simp only [Equiv.coe_fn_mk, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        haarGraph, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, false_and, and_false, true_and,
        or_false, false_or, not_false_eq_true, hiff]

private lemma cycle_of_mem_abelian_normal_left {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {a b : G} (ha1 : a ≠ 1) (hnc : a * b ≠ b * a)
    {N : Subgroup G} (hN_norm : N.Normal) (hN_ab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (haN : a ∈ N) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ haarGraph a b := by
  have hb_notN : b ∉ N := fun hbN => hnc (hN_ab a haN b hbN)
  set y : G := b⁻¹ * a * b
  have hyN : y ∈ N := by
    have := hN_norm.conj_mem a haN b⁻¹
    simpa [y, mul_assoc] using this
  have hay : a * y = y * a := hN_ab a haN y hyN
  have ha2_ne1 : a ^ 2 ≠ 1 := (odd_sq_eq_one_iff hodd).not.mpr ha1
  have hy_ne1 : y ≠ 1 := fun h => ha1 (by
    calc a = b * y * b⁻¹ := by simp only [y]; group
      _ = b * 1 * b⁻¹ := by rw [h]
      _ = 1 := by group)
  have hy_nea : y ≠ a := fun h => hnc (by
    calc a * b = b * y := by simp only [y]; group
      _ = b * a := by rw [h])
  have hy_ne_ainv : y ≠ a⁻¹ := odd_conj_inv_impossible hodd hnc
  have hdisj_bN : ∀ x ∈ N, ∀ z ∈ N, x ≠ b * z := fun x hx z hz heq =>
    hb_notN (by
      have : b = x * z⁻¹ := by rw [heq]; group
      rw [this]; exact N.mul_mem hx (N.inv_mem hz))
  have hN_a2 : (a ^ 2)⁻¹ ∈ N := N.inv_mem (N.pow_mem haN 2)
  by_cases hy2 : y = a ^ 2
  · -- Case 2a: y = a^2 => Explicit 8-cycle!
    refine ⟨3, by omega, ?_⟩
    rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
    let F : Fin 4 → G := ![1, a⁻¹, (a ^ 2)⁻¹, b * (a ^ 2)⁻¹]
    let T : Fin 4 → G := ![1, a⁻¹, b * (a ^ 2)⁻¹, a * b * (a ^ 2)⁻¹]
    have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
      fin_cases i <;> fin_cases j <;> simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] at heq
      all_goals try exact absurd hij (by decide)
      · exact ha1 (inv_eq_one.mp heq.symm)
      · exact ha2_ne1 (inv_eq_one.mp heq.symm)
      · exact hdisj_bN 1 N.one_mem _ hN_a2 heq
      · exact ha1 (by
          have : a ^ 2 * a⁻¹ = a ^ 2 * (a ^ 2)⁻¹ := congrArg (a ^ 2 * ·) heq
          simpa [sq, mul_assoc] using this)
      · exact hdisj_bN a⁻¹ (N.inv_mem haN) _ hN_a2 heq
      · exact hdisj_bN _ hN_a2 _ hN_a2 heq
    have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
      have hT3_eq : a * b * (a ^ 2)⁻¹ = b * (y * (a ^ 2)⁻¹) := by simp only [y]; group
      fin_cases i <;> fin_cases j <;> simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] at heq
      all_goals try exact absurd hij (by decide)
      · exact ha1 (inv_eq_one.mp heq.symm)
      · exact hdisj_bN 1 N.one_mem _ hN_a2 heq
      · exact hdisj_bN 1 N.one_mem _ (N.mul_mem hyN hN_a2) (by rwa [hT3_eq] at heq)
      · exact hdisj_bN a⁻¹ (N.inv_mem haN) _ hN_a2 heq
      · exact hdisj_bN a⁻¹ (N.inv_mem haN) _ (N.mul_mem hyN hN_a2) (by rwa [hT3_eq] at heq)
      · exact ha1 (by
          have : 1 * (b * (a ^ 2)⁻¹) = a * (b * (a ^ 2)⁻¹) := by rw [one_mul, ← mul_assoc]; exact heq
          exact (mul_right_cancel this).symm)
    refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
    · intro i
      fin_cases i <;> apply haarGraph_adj_ft
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (by dsimp [F, T]; group))
    · intro i
      fin_cases i <;> apply haarGraph_adj_tf
      · exact Or.inr (Or.inl (by dsimp [F, T]; group))
      · exact Or.inr (Or.inl (by dsimp [F, T]; group))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by
          dsimp [F, T]
          calc a * b * (a ^ 2)⁻¹ = b * (y * (a ^ 2)⁻¹) := by simp only [y]; group
            _ = b * 1 := by rw [hy2, mul_inv_cancel]
            _ = b := mul_one b
            _ = b * 1 := (mul_one b).symm))
  · by_cases hy2i : y = (a ^ 2)⁻¹
    · -- Case 2b: y = (a^2)⁻¹ => Explicit 8-cycle!
      refine ⟨3, by omega, ?_⟩
      rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
      let F : Fin 4 → G := ![1, b, y, a * y]
      let T : Fin 4 → G := ![b, a * b, a * y, 1]
      have hay_ne1 : a * y ≠ 1 := fun h => ha1 (by
        rw [hy2i] at h
        have : a⁻¹ = 1 := by calc a⁻¹ = a * (a ^ 2)⁻¹ := by group
          _ = 1 := h
        exact inv_eq_one.mp this)
      have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] at heq
        all_goals try exact absurd hij (by decide)
        · exact hdisj_bN 1 N.one_mem 1 N.one_mem (by simpa using heq)
        · exact hy_ne1 heq.symm
        · exact hay_ne1 heq.symm
        · exact hdisj_bN y hyN 1 N.one_mem (by simpa using heq.symm)
        · exact hdisj_bN (a * y) (N.mul_mem haN hyN) 1 N.one_mem (by simpa using heq.symm)
        · exact ha1 (by
            have : 1 * y = a * y := by simpa using heq
            exact (mul_right_cancel this).symm)
      have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
        have hab_eq : a * b = b * y := by simp only [y]; group
        fin_cases i <;> fin_cases j <;> simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha1 (by
            have : 1 * b = a * b := by simpa using heq
            exact (mul_right_cancel this).symm)
        · exact hdisj_bN (a * y) (N.mul_mem haN hyN) 1 N.one_mem (by simpa using heq.symm)
        · exact hdisj_bN 1 N.one_mem 1 N.one_mem (by simpa using heq.symm)
        · exact hdisj_bN (a * y) (N.mul_mem haN hyN) y hyN (by rw [← hab_eq]; exact heq.symm)
        · exact hdisj_bN 1 N.one_mem y hyN (by rw [← hab_eq]; exact heq.symm)
        · exact hay_ne1 heq
      refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
      · intro i
        fin_cases i <;> apply haarGraph_adj_ft
        · exact Or.inr (Or.inr (by dsimp [F, T]; group))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (by
            dsimp [F, T]
            calc (1 : G) = a ^ 2 * (a ^ 2)⁻¹ := by group
              _ = a * (a * y) := by rw [← hy2i, sq, mul_assoc]))
      · intro i
        fin_cases i <;> apply haarGraph_adj_tf
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by dsimp [F, T, y]; group))
        · exact Or.inl rfl
        · exact Or.inl rfl
    · -- Case 2c: y ∉ {1, a, a⁻¹, a^2, (a^2)⁻¹} => Explicit 16-cycle!
      refine ⟨4, by omega, ?_⟩
      rw [show (2 : ℕ) ^ 4 = 2 * 8 by norm_num]
      let F : Fin 8 → G := ![1, a⁻¹, (a ^ 2)⁻¹, b * (a ^ 2)⁻¹, y * (a ^ 2)⁻¹, y * a⁻¹, y, b]
      let T : Fin 8 → G := ![1, a⁻¹, b * (a ^ 2)⁻¹, a * b * (a ^ 2)⁻¹, y * a⁻¹, y, a * b, b]
      have hy_ak : ∀ (k : ℤ), (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) → y ≠ a ^ k := by
        intro k hk
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · simpa using hy_ne1
        · simpa using hy_nea
        · simpa using hy_ne_ainv
        · simpa using hy2
        · simpa using hy2i
      have hne_ay : ∀ (k1 k2 : ℤ) (s1 s2 : Bool),
          (-2 ≤ k1 ∧ k1 ≤ 0) → (-2 ≤ k2 ∧ k2 ≤ 0) →
          (s1 ≠ s2 ∨ k1 ≠ k2) →
          (if s1 then y else 1) * a ^ k1 ≠ (if s2 then y else 1) * a ^ k2 := by
        intro k1 k2 s1 s2 hk1 hk2 hne heq
        have hdiff_range : k1 - k2 = 0 ∨ k1 - k2 = 1 ∨ k1 - k2 = -1 ∨ k1 - k2 = 2 ∨ k1 - k2 = -2 := by omega
        have hdiff_range' : k2 - k1 = 0 ∨ k2 - k1 = 1 ∨ k2 - k1 = -1 ∨ k2 - k1 = 2 ∨ k2 - k1 = -2 := by omega
        cases s1 <;> cases s2
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          have hk_ne : k1 ≠ k2 := hne.resolve_left (by simp)
          have hrel : a ^ (k1 - k2) = 1 := by
            calc a ^ (k1 - k2) = a ^ k1 * a ^ (-k2) := by rw [sub_eq_add_neg, zpow_add]
              _ = a ^ k2 * a ^ (-k2) := by rw [heq]
              _ = 1 := by group
          rcases hdiff_range with h | h | h | h | h <;> rw [h] at hrel
          · omega
          · exact ha1 (by simpa using hrel)
          · exact ha1 (inv_eq_one.mp (by simpa using hrel))
          · exact ha2_ne1 (by simpa using hrel)
          · exact ha2_ne1 (inv_eq_one.mp (by simpa using hrel))
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          exact hy_ak (k1 - k2) hdiff_range (by
            calc y = y * a ^ k2 * a ^ (-k2) := by group
              _ = a ^ k1 * a ^ (-k2) := by rw [← heq]
              _ = a ^ (k1 - k2) := by rw [sub_eq_add_neg, zpow_add])
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          exact hy_ak (k2 - k1) hdiff_range' (by
            calc y = y * a ^ k1 * a ^ (-k1) := by group
              _ = a ^ k2 * a ^ (-k1) := by rw [heq]
              _ = a ^ (k2 - k1) := by rw [sub_eq_add_neg, zpow_add])
        · simp only [↓reduceIte] at heq
          have heq' : a ^ k1 = a ^ k2 := mul_left_cancel heq
          have hk_ne : k1 ≠ k2 := hne.resolve_left (by simp)
          have hrel : a ^ (k1 - k2) = 1 := by
            calc a ^ (k1 - k2) = a ^ k1 * a ^ (-k2) := by rw [sub_eq_add_neg, zpow_add]
              _ = a ^ k2 * a ^ (-k2) := by rw [heq']
              _ = 1 := by group
          rcases hdiff_range with h | h | h | h | h <;> rw [h] at hrel
          · omega
          · exact ha1 (by simpa using hrel)
          · exact ha1 (inv_eq_one.mp (by simpa using hrel))
          · exact ha2_ne1 (by simpa using hrel)
          · exact ha2_ne1 (inv_eq_one.mp (by simpa using hrel))
      have hne_coset : ∀ (b1 b2 s1 s2 : Bool) (k1 k2 : ℤ),
          (-2 ≤ k1 ∧ k1 ≤ 0) → (-2 ≤ k2 ∧ k2 ≤ 0) →
          (b1 ≠ b2 ∨ s1 ≠ s2 ∨ k1 ≠ k2) →
          (if b1 then b else 1) * ((if s1 then y else 1) * a ^ k1) ≠
          (if b2 then b else 1) * ((if s2 then y else 1) * a ^ k2) := by
        intro b1 b2 s1 s2 k1 k2 hk1 hk2 hne heq
        have hmem1 : (if s1 then y else 1) * a ^ k1 ∈ N :=
          N.mul_mem (by cases s1 <;> simp [hyN, N.one_mem]) (N.zpow_mem haN k1)
        have hmem2 : (if s2 then y else 1) * a ^ k2 ∈ N :=
          N.mul_mem (by cases s2 <;> simp [hyN, N.one_mem]) (N.zpow_mem haN k2)
        cases b1 <;> cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          exact hne_ay k1 k2 s1 s2 hk1 hk2 (hne.resolve_left (by simp)) heq
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          exact hdisj_bN _ hmem1 _ hmem2 heq
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at heq
          exact hdisj_bN _ hmem2 _ hmem1 heq.symm
        · simp only [↓reduceIte] at heq
          exact hne_ay k1 k2 s1 s2 hk1 hk2 (hne.resolve_left (by simp)) (mul_left_cancel heq)
      -- Express F and T in coset coordinates (in_bN, has_y, pow_a):
      let fC : Fin 8 → Bool × Bool × ℤ :=
        ![(false, false, 0), (false, false, -1), (false, false, -2), (true, false, -2),
          (false, true, -2), (false, true, -1), (false, true, 0), (true, false, 0)]
      let tC : Fin 8 → Bool × Bool × ℤ :=
        ![(false, false, 0), (false, false, -1), (true, false, -2), (true, true, -2),
          (false, true, -1), (false, true, 0), (true, true, 0), (true, false, 0)]
      have hF_eq : ∀ i, F i = (if (fC i).1 then b else 1) *
          ((if (fC i).2.1 then y else 1) * a ^ (fC i).2.2) := by
        intro i; fin_cases i <;> simp [F, fC]
      have hT_eq : ∀ i, T i = (if (tC i).1 then b else 1) *
          ((if (tC i).2.1 then y else 1) * a ^ (tC i).2.2) := by
        intro i; fin_cases i <;> simp [T, tC, y] <;> group
      have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
        rw [hF_eq i, hF_eq j] at heq
        exact hne_coset _ _ _ _ _ _ (by fin_cases i <;> decide) (by fin_cases j <;> decide)
          (by revert hij; fin_cases i <;> fin_cases j <;> decide) heq
      have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
        rw [hT_eq i, hT_eq j] at heq
        exact hne_coset _ _ _ _ _ _ (by fin_cases i <;> decide) (by fin_cases j <;> decide)
          (by revert hij; fin_cases i <;> fin_cases j <;> decide) heq
      refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
      · intro i
        fin_cases i <;> apply haarGraph_adj_ft
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (by dsimp [F, T]; group))
        · exact Or.inr (Or.inl (by
            dsimp [F, T]
            calc y * a⁻¹ = y * (a * (a ^ 2)⁻¹) := by group
              _ = a * (y * (a ^ 2)⁻¹) := by rw [← mul_assoc, ← hay, mul_assoc]))
        · exact Or.inr (Or.inl (by
            dsimp [F, T]
            calc y = y * (a * a⁻¹) := by group
              _ = a * (y * a⁻¹) := by rw [← mul_assoc, ← hay, mul_assoc]))
        · exact Or.inr (Or.inr (by dsimp [F, T, y]; group))
        · exact Or.inl rfl
      · intro i
        fin_cases i <;> apply haarGraph_adj_tf
        · exact Or.inr (Or.inl (by dsimp [F, T]; group))
        · exact Or.inr (Or.inl (by dsimp [F, T]; group))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by dsimp [F, T, y]; group))
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by dsimp [F, T]; group))

private lemma cycle_of_mem_abelian_normal {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {a b : G}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (hnc : a * b ≠ b * a)
    {N : Subgroup G} (hN_norm : N.Normal) (hN_ab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hmem : a ∈ N ∨ b ∈ N ∨ a⁻¹ * b ∈ N) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ haarGraph a b := by
  rcases hmem with haN | hbN | habN
  · exact cycle_of_mem_abelian_normal_left hodd ha1 hnc hN_norm hN_ab haN
  · rw [haarGraph_symm_swap]
    exact cycle_of_mem_abelian_normal_left hodd hb1 hnc.symm hN_norm hN_ab hbN
  · have h1 : a⁻¹ * b ≠ 1 := fun h => hab (by
      calc a = a * (a⁻¹ * b) := by rw [h, mul_one]
        _ = b := by group)
    have hnc' : (a⁻¹ * b) * a⁻¹ ≠ a⁻¹ * (a⁻¹ * b) := by
      intro h
      apply hnc
      calc a * b = a * (a * ((a⁻¹ * b) * a⁻¹)) * a := by group
        _ = a * (a * (a⁻¹ * (a⁻¹ * b))) * a := by rw [h]
        _ = b * a := by group
    obtain ⟨k, hk, ⟨f⟩⟩ :=
      cycle_of_mem_abelian_normal_left hodd h1 hnc' hN_norm hN_ab habN
    exact ⟨k, hk, ⟨(haarGraph_shift_left a b).toCopy.comp f⟩⟩

/- ### Section 4: Theorem 3 — Order-3 triple `(a, b, b⁻¹ * a)` -/

private lemma cycle_of_order_three_triple {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {a b : G}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (hnc : a * b ≠ b * a)
    (ha3 : a ^ 3 = 1) (hb3 : b ^ 3 = 1) (hba3 : (b⁻¹ * a) ^ 3 = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ haarGraph a b := by
  refine ⟨4, by omega, ?_⟩
  rw [show (2 : ℕ) ^ 4 = 2 * 8 by norm_num]
  have ha2 : a * a = a⁻¹ := by
    calc a * a = a ^ 2 := (sq a).symm
      _ = a ^ 3 * a⁻¹ := by rw [pow_succ]; group
      _ = 1 * a⁻¹ := by rw [ha3]
      _ = a⁻¹ := one_mul _
  have hb2 : b * b = b⁻¹ := by
    calc b * b = b ^ 2 := (sq b).symm
      _ = b ^ 3 * b⁻¹ := by rw [pow_succ]; group
      _ = 1 * b⁻¹ := by rw [hb3]
      _ = b⁻¹ := one_mul _
  have ha_sq_ne : a⁻¹ ≠ a := fun h => ha1 ((odd_sq_eq_one_iff hodd).mp (by
    calc a ^ 2 = a * a := sq a
      _ = a⁻¹ * a := by rw [h]
      _ = 1 := inv_mul_cancel a))
  have hb_sq_ne : b⁻¹ ≠ b := fun h => hb1 ((odd_sq_eq_one_iff hodd).mp (by
    calc b ^ 2 = b * b := sq b
      _ = b⁻¹ * b := by rw [h]
      _ = 1 := inv_mul_cancel b))
  have hba_eq : b⁻¹ * a * b⁻¹ * a = a⁻¹ * b := by
    have h1 : (b⁻¹ * a) * (b⁻¹ * a) * (b⁻¹ * a) = 1 := by
      simpa [pow_succ, mul_assoc] using hba3
    calc b⁻¹ * a * b⁻¹ * a = ((b⁻¹ * a) * (b⁻¹ * a) * (b⁻¹ * a)) * (a⁻¹ * b) := by group
      _ = 1 * (a⁻¹ * b) := by rw [h1]
      _ = a⁻¹ * b := one_mul _
  have hnot_b_pow_a : ∀ (k : ℤ), b ≠ a ^ k := by
    intro k h
    apply hnc; rw [h]; simpa [zpow_one] using zpow_mul_comm a 1 k
  have hconj_ne_pow : ∀ (k : ℤ), (k = 0 ∨ k = 1 ∨ k = -1) → b * a * b⁻¹ ≠ a ^ k := by
    intro k hk h
    rcases hk with rfl | rfl | rfl
    · exact ha1 (by
        calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
          _ = b⁻¹ * 1 * b := by simpa using congrArg (fun x => b⁻¹ * x * b) h
          _ = 1 := by group)
    · exact hnc (Eq.symm (by
        have h1 : b * a * b⁻¹ = a := by simpa using h
        calc b * a = (b * a * b⁻¹) * b := by group
          _ = a * b := by rw [h1]))
    · have h1 : b * a * b⁻¹ = a⁻¹ := by simpa using h
      have h2 : b⁻¹ * a * b = a⁻¹ := by
        have hi : b * a⁻¹ * b⁻¹ = a := by
          have := congrArg Inv.inv h1
          simpa [mul_assoc] using this
        have hsq : b ^ 2 * a = a * b ^ 2 := by
          calc b ^ 2 * a = b * (b * a * b⁻¹) * b := by rw [sq]; group
            _ = b * a⁻¹ * b := by rw [h1]
            _ = (b * a⁻¹ * b⁻¹) * b ^ 2 := by rw [sq]; group
            _ = a * b ^ 2 := by rw [hi]
        exact absurd (odd_commute_of_sq_commute hodd hsq).symm hnc
      exact odd_conj_inv_impossible hodd hnc h2
  have hbab_ne_pow : ∀ (k : ℤ), (k = 0 ∨ k = 1 ∨ k = -1) → b * a⁻¹ * b ≠ a ^ k := by
    intro k hk h
    rcases hk with rfl | rfl | rfl
    · simp only [zpow_zero] at h
      have hba_eq' : a = b ^ 2 := by
        calc a = b * (b * a⁻¹ * b)⁻¹ * b := by group
          _ = b * 1⁻¹ * b := by rw [h]
          _ = b ^ 2 := by rw [inv_one, mul_one, sq]
      exact hnc (by rw [hba_eq', sq]; group)
    · simp only [zpow_one] at h
      have hsq : (b * a⁻¹) ^ 2 = 1 := by
        calc (b * a⁻¹) ^ 2 = (b * a⁻¹ * b) * a⁻¹ := by rw [sq]; group
          _ = a * a⁻¹ := by rw [h]
          _ = 1 := mul_inv_cancel a
      have h1 : b * a⁻¹ = 1 := (odd_sq_eq_one_iff hodd).mp hsq
      exact hab (by
        calc a = (b * a⁻¹)⁻¹ * b := by group
          _ = 1⁻¹ * b := by rw [h1]
          _ = b := by group)
    · simp only [zpow_neg, zpow_one] at h
      have h1 : b⁻¹ * a = a * b := by
        have hinv := congrArg Inv.inv h
        simp only [mul_inv_rev, inv_inv] at hinv
        calc b⁻¹ * a = b⁻¹ * (a * b⁻¹) * b := by group
          _ = a * b := by rw [hinv]
      have h2 : (b⁻¹ * a) ^ 3 = b⁻¹ := by
        have hs : (b⁻¹ * a) * (b⁻¹ * a) = a * a := by
          calc (b⁻¹ * a) * (b⁻¹ * a) = (a * b) * (b⁻¹ * a) := by rw [h1]
            _ = a * a := by group
        calc (b⁻¹ * a) ^ 3 = (b⁻¹ * a) * ((b⁻¹ * a) * (b⁻¹ * a)) := by rw [pow_succ, pow_two]; group
          _ = (b⁻¹ * a) * (a * a) := by rw [hs]
          _ = b⁻¹ * (a * (a * a)) := by group
          _ = b⁻¹ * a ^ 3 := by rw [pow_succ, pow_two]; group
          _ = b⁻¹ := by rw [ha3, mul_one]
      exact hb1 (inv_eq_one.mp (h2.symm.trans hba3))
  -- Prove all 9 vertices across F and T are pairwise distinct!
  let V : Fin 9 → G := ![1, a⁻¹, a, b⁻¹ * a, a⁻¹ * b⁻¹ * a, a * b⁻¹ * a,
    b * a * b⁻¹ * a, a⁻¹ * b, b]
  have hpow_ne : ∀ (k1 k2 : ℤ), (k1 = 0 ∨ k1 = -1 ∨ k1 = 1) → (k2 = 0 ∨ k2 = -1 ∨ k2 = 1) →
      k1 ≠ k2 → a ^ k1 ≠ a ^ k2 := by
    intro k1 k2 h1 h2 hne heq
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    all_goals try exact hne rfl
    · exact ha1 (inv_eq_one.mp (by simpa using heq.symm))
    · exact ha1 (by simpa using heq.symm)
    · exact ha1 (inv_eq_one.mp (by simpa using heq))
    · exact ha_sq_ne (by simpa using heq)
    · exact ha1 (by simpa using heq)
    · exact ha_sq_ne (by simpa using heq.symm)
  have hV_inj : Function.Injective V := injective_of_lt fun i j hij heq => by
    -- Helper: a^k ≠ a^m * (b⁻¹ * a)
    have hAB : ∀ (k m : ℤ), a ^ k ≠ a ^ m * (b⁻¹ * a) := fun k m h =>
      hnot_b_pow_a (1 - k + m) (by
        calc b = a * (a ^ m * (b⁻¹ * a))⁻¹ * a ^ m := by group
          _ = a * (a ^ k)⁻¹ * a ^ m := by rw [← h]
          _ = a ^ (1 : ℤ) * a ^ (-k) * a ^ m := by simp
          _ = a ^ (1 - k + m) := by rw [← zpow_add, ← zpow_add]; rfl)
    -- Helper: a^k ≠ b * a * b⁻¹ * a
    have hAC : ∀ (k : ℤ), (k = 0 ∨ k = -1 ∨ k = 1) → a ^ k ≠ b * a * b⁻¹ * a := fun k hk h => by
      have h1 : b * a * b⁻¹ = a ^ (k - 1) := by
        calc b * a * b⁻¹ = (b * a * b⁻¹ * a) * a⁻¹ := by group
          _ = a ^ k * a ^ (-1 : ℤ) := by rw [← h]; simp
          _ = a ^ (k - 1) := by rw [← zpow_add]; rfl
      rcases hk with rfl | rfl | rfl
      · exact hconj_ne_pow (-1) (Or.inr (Or.inr rfl)) h1
      · have h2 : a ^ (-1 - 1 : ℤ) = a ^ (1 : ℤ) := by
          calc a ^ (-1 - 1 : ℤ) = (a * a)⁻¹ := by group
            _ = (a⁻¹)⁻¹ := by rw [ha2]
            _ = a ^ (1 : ℤ) := by simp
        exact hconj_ne_pow 1 (Or.inr (Or.inl rfl)) (h1.trans h2)
      · exact hconj_ne_pow 0 (Or.inl rfl) (by simpa using h1)
    -- Helper: a^k ≠ a^m * b
    have hAD : ∀ (k m : ℤ), a ^ k ≠ a ^ m * b := fun k m h =>
      hnot_b_pow_a (k - m) (by
        calc b = a ^ (-m) * (a ^ m * b) := by group
          _ = a ^ (-m) * a ^ k := by rw [← h]
          _ = a ^ (k - m) := by rw [← zpow_add]; congr 1; omega)
    -- Helper: a^k * (b⁻¹ * a) ≠ b * a * b⁻¹ * a
    have hBC : ∀ (k : ℤ), (k = 0 ∨ k = -1 ∨ k = 1) → a ^ k * (b⁻¹ * a) ≠ b * a * b⁻¹ * a := fun k hk h => by
      have h1 : a ^ k * b⁻¹ = b * a * b⁻¹ := by
        have h2 : (a ^ k * b⁻¹) * a = (b * a * b⁻¹) * a := by simpa [mul_assoc] using h
        exact mul_right_cancel h2
      have h2 : b * a * b⁻¹ = a ^ k := by
        -- Wait: a^k * b⁻¹ = b * a * b⁻¹ => a^k = b * a => b * a * b⁻¹? No: mul_right_cancel gives a^k = b*a!
        have h3 : a ^ k = b * a := mul_right_cancel h1
        exact absurd (by
          calc b = (b * a) * a⁻¹ := by group
            _ = a ^ k * a ^ (-1 : ℤ) := by rw [← h3]; simp
            _ = a ^ (k - 1) := by rw [← zpow_add]; rfl) (hnot_b_pow_a (k - 1))
      exact hconj_ne_pow k (by rcases hk with rfl | rfl | rfl <;> tauto) h2
    -- Helper: a^k * (b⁻¹ * a) ≠ a^m * b
    have hBD : ∀ (k m : ℤ), (k = 0 ∨ k = -1 ∨ k = 1) → (m = -1 ∨ m = 0) →
        a ^ k * (b⁻¹ * a) ≠ a ^ m * b := fun k m hk hm h => by
      have h1 : b * a⁻¹ * b = a ^ (k - m) := by
        have h2 : a ^ (-m) * a ^ k = b * a⁻¹ * b := by
          calc a ^ (-m) * a ^ k = a ^ (-m) * (a ^ k * (b⁻¹ * a)) * (a⁻¹ * b) := by group
            _ = a ^ (-m) * (a ^ m * b) * (a⁻¹ * b) := by rw [h]
            _ = b * a⁻¹ * b := by group
        rw [← h2, ← zpow_add]; congr 1; omega
      have hmod : k - m = 0 ∨ k - m = 1 ∨ k - m = -1 ∨ k - m = 2 := by
        rcases hk with rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> omega
      rcases hmod with h2 | h2 | h2 | h2 <;> rw [h2] at h1
      · exact hbab_ne_pow 0 (Or.inl rfl) h1
      · exact hbab_ne_pow 1 (Or.inr (Or.inl rfl)) h1
      · exact hbab_ne_pow (-1) (Or.inr (Or.inr rfl)) h1
      · exact hbab_ne_pow (-1) (Or.inr (Or.inr rfl)) (h1.trans (by
          calc a ^ (2 : ℤ) = a * a := by rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add]; simp
            _ = a ^ (-1 : ℤ) := by rw [ha2]; simp))
    fin_cases i <;> fin_cases j <;> simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.head_fin_const] at heq
    all_goals try exact absurd hij (by decide)
    -- (0, 1..8)
    · exact hpow_ne 0 (-1) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) (by simpa using heq)
    · exact hpow_ne 0 1 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) (by simpa using heq)
    · exact hAB 0 0 (by simpa using heq)
    · exact hAB 0 (-1) (by simpa [mul_assoc] using heq)
    · exact hAB 0 1 (by simpa [mul_assoc] using heq)
    · exact hAC 0 (Or.inl rfl) (by simpa using heq)
    · exact hAD 0 (-1) (by simpa using heq)
    · exact hAD 0 0 (by simpa using heq)
    -- (1, 2..8)
    · exact hpow_ne (-1) 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) (by simpa using heq)
    · exact hAB (-1) 0 (by simpa using heq)
    · exact hAB (-1) (-1) (by simpa [mul_assoc] using heq)
    · exact hAB (-1) 1 (by simpa [mul_assoc] using heq)
    · exact hAC (-1) (Or.inr (Or.inl rfl)) (by simpa using heq)
    · exact hAD (-1) (-1) (by simpa using heq)
    · exact hAD (-1) 0 (by simpa using heq)
    -- (2, 3..8)
    · exact hAB 1 0 (by simpa using heq)
    · exact hAB 1 (-1) (by simpa [mul_assoc] using heq)
    · exact hAB 1 1 (by simpa [mul_assoc] using heq)
    · exact hAC 1 (Or.inr (Or.inr rfl)) (by simpa using heq)
    · exact hAD 1 (-1) (by simpa using heq)
    · exact hAD 1 0 (by simpa using heq)
    -- (3, 4..8)
    · exact ha1 (inv_eq_one.mp (mul_right_cancel (b := b⁻¹ * a) (by simpa [mul_assoc] using heq.symm)))
    · exact ha1 (mul_right_cancel (b := b⁻¹ * a) (by simpa [mul_assoc] using heq.symm))
    · exact hBC 0 (Or.inl rfl) (by simpa using heq)
    · exact hBD 0 (-1) (Or.inl rfl) (Or.inl rfl) (by simpa using heq)
    · exact hBD 0 0 (Or.inl rfl) (Or.inr rfl) (by simpa using heq)
    -- (4, 5..8)
    · exact ha_sq_ne (mul_right_cancel (b := b⁻¹ * a) (by simpa [mul_assoc] using heq))
    · exact hBC (-1) (Or.inr (Or.inl rfl)) (by simpa [mul_assoc] using heq)
    · exact hBD (-1) (-1) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by simpa [mul_assoc] using heq)
    · exact hBD (-1) 0 (Or.inr (Or.inl rfl)) (Or.inr rfl) (by simpa [mul_assoc] using heq)
    -- (5, 6..8)
    · exact hBC 1 (Or.inr (Or.inr rfl)) (by simpa [mul_assoc] using heq)
    · exact hBD 1 (-1) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by simpa [mul_assoc] using heq)
    · exact hBD 1 0 (Or.inr (Or.inr rfl)) (Or.inr rfl) (by simpa [mul_assoc] using heq)
    -- (6, 7..8)
    · rw [← hba_eq] at heq
      exact hb_sq_ne (mul_right_cancel (b := a * b⁻¹ * a) (by simpa [mul_assoc] using heq.symm))
    · exact hnot_b_pow_a (-1) (by
        have h1 : a * b⁻¹ * a = 1 := mul_left_cancel (a := b) (by simpa [mul_assoc] using heq.symm)
        calc b = a * a := by
              calc b = a * (a * b⁻¹ * a)⁻¹ * a := by group
                _ = a * 1⁻¹ * a := by rw [h1]
                _ = a * a := by group
          _ = a ^ (-1 : ℤ) := by rw [ha2]; simp)
    -- (7, 8)
    · exact ha1 (inv_eq_one.mp (mul_right_cancel (b := b) (by simpa using heq)))
  let idxF : Fin 8 → Fin 9 := fun i => ⟨i.val, by omega⟩
  let idxT : Fin 8 → Fin 9 := fun i => if i.val < 5 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  let F : Fin 8 → G := V ∘ idxF
  let T : Fin 8 → G := V ∘ idxT
  have hF : Function.Injective F := hV_inj.comp fun i j h => Fin.ext (by
    simpa [idxF] using congrArg Fin.val h)
  have hT : Function.Injective T := hV_inj.comp fun i j h => Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only [idxT] at hv
    split_ifs at hv <;> simp_all <;> omega)
  refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
  · intro i
    fin_cases i <;> apply haarGraph_adj_ft
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by dsimp [F, T, idxF, idxT, V]; group))
    · exact Or.inr (Or.inr (by
        dsimp [F, T, idxF, idxT, V]
        rw [← hba_eq]
        calc b⁻¹ * a * b⁻¹ * a = (b * b) * a * b⁻¹ * a := by rw [hb2]
          _ = b * (b * a * b⁻¹ * a) := by group))
    · exact Or.inr (Or.inl (by dsimp [F, T, idxF, idxT, V]; group))
  · intro i
    fin_cases i <;> apply haarGraph_adj_tf
    · exact Or.inr (Or.inl (by dsimp [F, T, idxF, idxT, V]; group))
    · exact Or.inr (Or.inl (by dsimp [F, T, idxF, idxT, V]; rw [ha2]))
    · exact Or.inr (Or.inr (by dsimp [F, T, idxF, idxT, V]; group))
    · exact Or.inr (Or.inl (by dsimp [F, T, idxF, idxT, V]; group))
    · exact Or.inr (Or.inl (by
        dsimp [F, T, idxF, idxT, V]
        calc a⁻¹ * b⁻¹ * a = (a * a) * b⁻¹ * a := by rw [ha2]
          _ = a * (a * b⁻¹ * a) := by group))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by dsimp [F, T, idxF, idxT, V]; group))

/- ### Section 5: Sylow & p-group classification pushing `21 ≤ |G|` to `55 ≤ |G|` -/

private lemma mul_comm_of_card_prime {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) : ∀ x y : G, x * y = y * x := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
  exact (IsCyclic.commGroup (α := G)).mul_comm

private lemma mul_comm_of_cyclic_quot_center {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : ∀ x y : G, x * y = y * x := by
  obtain ⟨g0q, hg0q⟩ := hcyc.exists_generator
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g0q
  intro x y
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg0q (QuotientGroup.mk x))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg0q (QuotientGroup.mk y))
  have hx : g0 ^ (-i) * x ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, zpow_neg, hi,
        inv_mul_cancel]
  have hy : g0 ^ (-j) * y ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, zpow_neg, hj,
        inv_mul_cancel]
  set zx := g0 ^ (-i) * x
  set zy := g0 ^ (-j) * y
  have hxeq : x = g0 ^ i * zx := by simp [zx, ← mul_assoc, ← zpow_add]
  have hyeq : y = g0 ^ j * zy := by simp [zy, ← mul_assoc, ← zpow_add]
  rw [hxeq, hyeq]
  have hczx : ∀ w : G, w * zx = zx * w := fun w => Subgroup.mem_center_iff.mp hx w
  have hczy : ∀ w : G, w * zy = zy * w := fun w => Subgroup.mem_center_iff.mp hy w
  calc g0 ^ i * zx * (g0 ^ j * zy) = g0 ^ i * (zx * g0 ^ j) * zy := by group
    _ = g0 ^ i * (g0 ^ j * zx) * zy := by rw [← hczx (g0 ^ j)]
    _ = (g0 ^ i * g0 ^ j) * (zx * zy) := by group
    _ = (g0 ^ j * g0 ^ i) * (zy * zx) := by rw [← zpow_add, add_comm i j, zpow_add, ← hczx zy]
    _ = g0 ^ j * (g0 ^ i * zy) * zx := by group
    _ = g0 ^ j * (zy * g0 ^ i) * zx := by rw [hczy (g0 ^ i)]
    _ = g0 ^ j * zy * (g0 ^ i * zx) := by group

private lemma mul_comm_of_card_prime_sq {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (n := 2) hcard
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; have := hp.two_le; nlinarith)
  have hznt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hznt
  have hz_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk2, hzk⟩ := (Nat.dvd_prime_pow hp).mp hz_dvd
  have hk_ge1 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hzk; omega
  have hmul := Subgroup.card_mul_index (Subgroup.center G)
  rw [hcard, hzk] at hmul
  have hq_card : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index :=
    Subgroup.index_eq_card _
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hi : (Subgroup.center G).index = p := by
        have hp_pos : 0 < p := hp.pos
        have : p * (Subgroup.center G).index = p * p := by simpa [sq] using hmul
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      exact isCyclic_of_prime_card (hq_card.trans hi)
    · have hi : (Subgroup.center G).index = 1 := by
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have : p ^ 2 * (Subgroup.center G).index = p ^ 2 * 1 := by simpa using hmul
        exact Nat.eq_of_mul_eq_mul_left hp2_pos this
      have : Subsingleton (G ⧸ Subgroup.center G) :=
        (Nat.card_eq_one_iff_exists.mp (hq_card.trans hi)).elim fun a ha =>
          ⟨fun u v => (ha u).trans (ha v).symm⟩
      infer_instance
  exact mul_comm_of_cyclic_quot_center hcyc

private lemma center_comm_of_card_prime_cube {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 3) (a b : G) :
    a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (n := 3) hcard
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; have := hp.two_le; nlinarith [pow_two p])
  have hznt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hznt
  have hz_dvd : Nat.card (Subgroup.center G) ∣ p ^ 3 := hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk3, hzk⟩ := (Nat.dvd_prime_pow hp).mp hz_dvd
  have hk_ge1 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hzk; omega
  have hmul := Subgroup.card_mul_index (Subgroup.center G)
  rw [hcard, hzk] at hmul
  have hq_card : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index :=
    Subgroup.index_eq_card _
  letI : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  have hq_ab : ∀ x y : G ⧸ Subgroup.center G, x * y = y * x := by
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hi : (Subgroup.center G).index = p ^ 2 := by
        have : p * (Subgroup.center G).index = p * p ^ 2 := by
          simpa [pow_succ, mul_comm] using hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      exact mul_comm_of_card_prime_sq hp (hq_card.trans hi)
    · have hi : (Subgroup.center G).index = p := by
        have : p ^ 2 * (Subgroup.center G).index = p ^ 2 * p := by
          simpa [pow_succ] using hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
      exact mul_comm_of_card_prime hp (hq_card.trans hi)
    · have hi : (Subgroup.center G).index = 1 := by
        have : p ^ 3 * (Subgroup.center G).index = p ^ 3 * 1 := by simpa using hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) this
      have : Subsingleton (G ⧸ Subgroup.center G) :=
        (Nat.card_eq_one_iff_exists.mp (hq_card.trans hi)).elim fun a ha =>
          ⟨fun u v => (ha u).trans (ha v).symm⟩
      intro x y; exact Subsingleton.elim _ _
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hq_ab (QuotientGroup.mk a) (QuotientGroup.mk b)]
  group

private lemma mul_comm_of_normal_coprime_abelian {G : Type*} [Group G] [Fintype G]
    (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal)
    (hHab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hKab : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K))
    (hprod : Nat.card H * Nat.card K = Nat.card G) :
    ∀ x y : G, x * y = y * x := by
  classical
  have hdisj : Disjoint H K := Subgroup.disjoint_def.mpr fun {x} hxH hxK => by
    have hd1 : orderOf (⟨x, hxH⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
    have hd2 : orderOf (⟨x, hxK⟩ : K) ∣ Nat.card K := orderOf_dvd_natCard _
    have heq1 : orderOf x = orderOf (⟨x, hxH⟩ : H) := Subgroup.orderOf_coe (⟨x, hxH⟩ : H)
    have heq2 : orderOf x = orderOf (⟨x, hxK⟩ : K) := Subgroup.orderOf_coe (⟨x, hxK⟩ : K)
    have hd : orderOf x ∣ Nat.gcd (Nat.card H) (Nat.card K) :=
      Nat.dvd_gcd (heq1 ▸ hd1) (heq2 ▸ hd2)
    rw [hcop.gcd_eq_one] at hd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  have hcomm_HK : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := by
    intro h hh k hk
    have hcH : h * k * h⁻¹ * k⁻¹ ∈ H := by
      have : k * h⁻¹ * k⁻¹ ∈ H := hH.conj_mem h⁻¹ (H.inv_mem hh) k
      simpa [mul_assoc] using H.mul_mem hh this
    have hcK : h * k * h⁻¹ * k⁻¹ ∈ K := by
      have : h * k * h⁻¹ ∈ K := hK.conj_mem k hk h
      exact K.mul_mem this (K.inv_mem hk)
    have h1 : h * k * h⁻¹ * k⁻¹ = 1 := Subgroup.disjoint_def.mp hdisj hcH hcK
    calc h * k = (h * k * h⁻¹ * k⁻¹) * (k * h) := by group
      _ = 1 * (k * h) := by rw [h1]
      _ = k * h := one_mul _
  have hsurj : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k := by
    let f : H × K → G := fun p => p.1.1 * p.2.1
    have hfinj : Function.Injective f := by
      intro ⟨⟨h1, hh1⟩, ⟨k1, hk1⟩⟩ ⟨⟨h2, hh2⟩, ⟨k2, hk2⟩⟩ heq
      dsimp only [f] at heq
      have hH_mem : h2⁻¹ * h1 ∈ H := H.mul_mem (H.inv_mem hh2) hh1
      have hK_mem : k2 * k1⁻¹ ∈ K := K.mul_mem hk2 (K.inv_mem hk1)
      have hlink : h2⁻¹ * h1 = k2 * k1⁻¹ := by
        calc h2⁻¹ * h1 = h2⁻¹ * (h1 * k1) * k1⁻¹ := by group
          _ = h2⁻¹ * (h2 * k2) * k1⁻¹ := by rw [heq]
          _ = k2 * k1⁻¹ := by group
      have h1_eq : h2⁻¹ * h1 = 1 :=
        Subgroup.disjoint_def.mp hdisj hH_mem (hlink ▸ hK_mem)
      have hh : h1 = h2 := by
        calc h1 = h2 * (h2⁻¹ * h1) := by group
          _ = h2 * 1 := by rw [h1_eq]
          _ = h2 := mul_one h2
      have hk : k1 = k2 := by
        rw [hh] at heq; exact mul_left_cancel heq
      exact Prod.ext (Subtype.ext hh) (Subtype.ext hk)
    have hcard_eq : Fintype.card (H × K) = Fintype.card G := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card]
      exact hprod
    have hfsurj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
    intro g
    obtain ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, rfl⟩ := hfsurj g
    exact ⟨h, hh, k, hk, rfl⟩
  intro x y
  obtain ⟨h1, hh1, k1, hk1, rfl⟩ := hsurj x
  obtain ⟨h2, hh2, k2, hk2, rfl⟩ := hsurj y
  calc (h1 * k1) * (h2 * k2) = h1 * (k1 * h2) * k2 := by group
    _ = h1 * (h2 * k1) * k2 := by rw [← hcomm_HK h2 hh2 k1 hk1]
    _ = (h1 * h2) * (k1 * k2) := by group
    _ = (h2 * h1) * (k2 * k1) := by rw [hHab h1 hh1 h2 hh2, hKab k1 hk1 k2 hk2]
    _ = h2 * (h1 * k2) * k1 := by group
    _ = h2 * (k2 * h1) * k1 := by rw [hcomm_HK h1 hh1 k2 hk2]
    _ = (h2 * k2) * (h1 * k1) := by group

private lemma mul_comm_of_card_pq_not_dvd {G : Type*} [Group G] [Fintype G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hnd : q % p ≠ 1)
    (hcard : Nat.card G = p * q) : ∀ x y : G, x * y = y * x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hP_card : ∀ P : Sylow p G, Nat.card P = p := by
    intro P; rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega))]
  have hQ_card : ∀ Q : Sylow q G, Nat.card Q = q := by
    intro Q; rw [Q.card_eq_multiplicity, hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd) (by omega))]
  have hP_idx : ∀ P : Sylow p G, P.toSubgroup.index = q := fun P => by
    have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP_card P, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hQ_idx : ∀ Q : Sylow q G, Q.toSubgroup.index = p := fun Q => by
    have hmul := Subgroup.card_mul_index Q.toSubgroup; rw [hQ_card Q, hcard] at hmul
    have : q * Q.toSubgroup.index = q * p := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have hsubP : Subsingleton (Sylow p G) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hdvd : Nat.card (Sylow p G) ∣ q := hP_idx P ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    have h1 : Nat.card (Sylow p G) = 1 := by
      rcases (Nat.dvd_prime hq).mp hdvd with h | h
      · exact h
      · rw [h, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
        exact absurd hmod hnd
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hsubQ : Subsingleton (Sylow q G) := by
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
    have hdvd : Nat.card (Sylow q G) ∣ p := hQ_idx Q ▸ Sylow.card_dvd_index Q
    have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
    have h1 : Nat.card (Sylow q G) = 1 := by
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · exact h
      · rw [h, Nat.ModEq, Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.one_lt] at hmod
        have := hp.two_le; omega
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hPn : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have hQn : Q.toSubgroup.Normal := Sylow.normal_of_subsingleton Q
  have hPab : ∀ x ∈ P.toSubgroup, ∀ y ∈ P.toSubgroup, x * y = y * x := fun x hx y hy => by
    have hc := mul_comm_of_card_prime hp (hP_card P) ⟨x, hx⟩ ⟨y, hy⟩
    exact congrArg Subtype.val hc
  have hQab : ∀ x ∈ Q.toSubgroup, ∀ y ∈ Q.toSubgroup, x * y = y * x := fun x hx y hy => by
    have hc := mul_comm_of_card_prime hq (hQ_card Q) ⟨x, hx⟩ ⟨y, hy⟩
    exact congrArg Subtype.val hc
  have hcop : Nat.Coprime (Nat.card P.toSubgroup) (Nat.card Q.toSubgroup) := by
    rw [hP_card P, hQ_card Q]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega))
  exact mul_comm_of_normal_coprime_abelian P.toSubgroup Q.toSubgroup hPn hQn hPab hQab hcop
    (by rw [hP_card P, hQ_card Q, hcard])

private lemma mul_comm_of_card_45 {G : Type*} [Group G] [Fintype G]
    (hcard : Nat.card G = 45) : ∀ x y : G, x * y = y * x := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP3_card : ∀ P : Sylow 3 G, Nat.card P = 9 := fun P => by
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 45 3 = 2 := by
      have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by norm_num
      rw [h45, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    rw [this]; norm_num
  have hP5_card : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P => by
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 45 5 = 1 := by
      have h45 : (45 : ℕ) = 3 ^ 2 * 5 := by norm_num
      rw [h45, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)]
    rw [this]; norm_num
  have hsub3 : Subsingleton (Sylow 3 G) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have hidx : P.toSubgroup.index = 5 := by
      have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP3_card P, hcard] at hmul; omega
    have hdvd : Nat.card (Sylow 3 G) ∣ 5 := hidx ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    have hle : Nat.card (Sylow 3 G) ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have h1 : Nat.card (Sylow 3 G) = 1 := by
      interval_cases h : Nat.card (Sylow 3 G) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hsub5 : Subsingleton (Sylow 5 G) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
    have hidx : P.toSubgroup.index = 9 := by
      have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP5_card P, hcard] at hmul; omega
    have hdvd : Nat.card (Sylow 5 G) ∣ 9 := hidx ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
    have hle : Nat.card (Sylow 5 G) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    have h1 : Nat.card (Sylow 5 G) = 1 := by
      interval_cases h : Nat.card (Sylow 5 G) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 G))
  have hP3ab : ∀ x ∈ P3.toSubgroup, ∀ y ∈ P3.toSubgroup, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (mul_comm_of_card_prime_sq (by decide : Nat.Prime 3) (hP3_card P3) ⟨x, hx⟩ ⟨y, hy⟩)
  have hP5ab : ∀ x ∈ P5.toSubgroup, ∀ y ∈ P5.toSubgroup, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (mul_comm_of_card_prime (by decide : Nat.Prime 5) (hP5_card P5) ⟨x, hx⟩ ⟨y, hy⟩)
  exact mul_comm_of_normal_coprime_abelian P3.toSubgroup P5.toSubgroup
    (Sylow.normal_of_subsingleton P3) (Sylow.normal_of_subsingleton P5) hP3ab hP5ab
    (by rw [hP3_card P3, hP5_card P5]; decide) (by rw [hP3_card P3, hP5_card P5, hcard])

private lemma cycle_of_card_three_mul_prime {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hcard : Nat.card G = 3 * p)
    {a b : G} (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) (hnc : a * b ≠ b * a) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ haarGraph a b := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hP_card : ∀ P : Sylow p G, Nat.card P = p := fun P => by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (by decide) hp.ne_zero]
    simp [hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd) (by omega))]
  have hP_idx : ∀ P : Sylow p G, P.toSubgroup.index = 3 := fun P => by
    have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP_card P, hcard] at hmul
    have : p * P.toSubgroup.index = p * 3 := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hsubP : Subsingleton (Sylow p G) := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hdvd : Nat.card (Sylow p G) ∣ 3 := hP_idx P ▸ Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    have h1 : Nat.card (Sylow p G) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
      · exact h
      · rw [h, Nat.ModEq, Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hp.one_lt] at hmod; omega
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  set N : Subgroup G := P.toSubgroup
  have hN_norm : N.Normal := Sylow.normal_of_subsingleton P
  have hN_card : Nat.card N = p := hP_card P
  have hN_idx : N.index = 3 := hP_idx P
  have hN_ab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (mul_comm_of_card_prime hp hN_card ⟨x, hx⟩ ⟨y, hy⟩)
  by_cases hmem : a ∈ N ∨ b ∈ N ∨ a⁻¹ * b ∈ N
  · exact cycle_of_mem_abelian_normal hodd ha1 hb1 hab hnc hN_norm hN_ab hmem
  · push Not at hmem
    obtain ⟨haN, hbN, habN⟩ := hmem
    -- Every x ∉ N satisfies x ^ 3 = 1 (else x^3 generates N, making G abelian!)
    have hq_card : Nat.card (G ⧸ N) = 3 := (Subgroup.index_eq_card N).trans hN_idx
    have hpow3 : ∀ x : G, x ∉ N → x ^ 3 = 1 := by
      intro x hxN
      have hx3N : x ^ 3 ∈ N := by
        let : Fintype (G ⧸ N) := Fintype.ofFinite _
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_card, Nat.card_eq_fintype_card,
            pow_card_eq_one]
      by_contra hx3_ne1
      -- Since |N| = p is prime and x^3 ∈ N \ {1}, zpowers (x^3) = N
      have hord : orderOf (⟨x ^ 3, hx3N⟩ : N) = p := by
        have hdvd : orderOf (⟨x ^ 3, hx3N⟩ : N) ∣ p := hN_card ▸ orderOf_dvd_natCard _
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
        · exfalso; exact hx3_ne1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h1))
        · exact hp_eq
      have hN_gen : ∀ n ∈ N, ∃ k : ℕ, (x ^ 3) ^ k = n := by
        intro n hn
        have hsub : Subgroup.zpowers (⟨x ^ 3, hx3N⟩ : N) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, hord, hN_card]
        have hmem_z : (⟨n, hn⟩ : N) ∈ Subgroup.zpowers (⟨x ^ 3, hx3N⟩ : N) := by
          rw [hsub]; exact Subgroup.mem_top _
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
        refine ⟨(z % (p : ℤ)).toNat, ?_⟩
        have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by exact_mod_cast hp.ne_zero)
        have hpow_p : (⟨x ^ 3, hx3N⟩ : N) ^ (p : ℤ) = 1 := by
          rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
        have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + z % (p : ℤ) := (Int.mul_ediv_add_emod z p).symm
        have heq_sub : (⟨x ^ 3, hx3N⟩ : N) ^ (z % (p : ℤ)).toNat = ⟨n, hn⟩ := by
          rw [← hz]
          conv_rhs => rw [hdiv]
          rw [zpow_add, zpow_mul, hpow_p, one_zpow, one_mul, ← zpow_natCast,
              Int.toNat_of_nonneg hnn]
        exact congrArg Subtype.val heq_sub
      have hx_comm_N : ∀ n ∈ N, x * n = n * x := by
        intro n hn
        obtain ⟨k, rfl⟩ := hN_gen n hn
        rw [← pow_mul, ← pow_succ', ← pow_succ]
      -- Since G/N has order 3 (prime) and q x ≠ 1, every g ∈ G has the form x^r * n with n ∈ N
      have hqx_ne1 : (QuotientGroup.mk x : G ⧸ N) ≠ 1 :=
        fun h => hxN ((QuotientGroup.eq_one_iff x).mp h)
      have hqx_ord : orderOf (QuotientGroup.mk x : G ⧸ N) = 3 := by
        have hdvd : orderOf (QuotientGroup.mk x : G ⧸ N) ∣ 3 := hq_card ▸ orderOf_dvd_natCard _
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hqx_ne1
        · exact h3
      have hdecomp : ∀ g : G, ∃ r : ℕ, ∃ n ∈ N, g = x ^ r * n := by
        intro g
        have htop : Subgroup.zpowers (QuotientGroup.mk x : G ⧸ N) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hqx_ord, hq_card]
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk g))
        set r := (z % (3 : ℤ)).toNat
        have hnn : 0 ≤ z % (3 : ℤ) := Int.emod_nonneg z (by decide)
        have hpow3q : (QuotientGroup.mk x : G ⧸ N) ^ (3 : ℤ) = 1 := by
          rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, ← hqx_ord, pow_orderOf_eq_one]
        have hdiv : z = (3 : ℤ) * (z / (3 : ℤ)) + z % (3 : ℤ) := (Int.mul_ediv_add_emod z 3).symm
        have hqr : (QuotientGroup.mk (x ^ r) : G ⧸ N) = QuotientGroup.mk g := by
          rw [QuotientGroup.mk_pow, ← hz]
          conv_rhs => rw [hdiv]
          rw [zpow_add, zpow_mul, hpow3q, one_zpow, one_mul, ← zpow_natCast,
              Int.toNat_of_nonneg hnn]
        have hn : (x ^ r)⁻¹ * g ∈ N := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqr, inv_mul_cancel]
        exact ⟨r, (x ^ r)⁻¹ * g, hn, by group⟩
      -- Hence G is abelian, contradicting hnc!
      obtain ⟨r1, n1, hn1, ha_eq⟩ := hdecomp a
      obtain ⟨r2, n2, hn2, hb_eq⟩ := hdecomp b
      have hxr_comm : ∀ (r : ℕ) (n : G), n ∈ N → x ^ r * n = n * x ^ r := fun r n hn =>
        (show Commute x n from hx_comm_N n hn).pow_left r
      apply hnc
      rw [ha_eq, hb_eq]
      calc (x ^ r1 * n1) * (x ^ r2 * n2) = x ^ r1 * (n1 * x ^ r2) * n2 := by group
        _ = x ^ r1 * (x ^ r2 * n1) * n2 := by rw [← hxr_comm r2 n1 hn1]
        _ = (x ^ r1 * x ^ r2) * (n1 * n2) := by group
        _ = (x ^ r2 * x ^ r1) * (n2 * n1) := by
              rw [← pow_add, add_comm r1 r2, pow_add, hN_ab n1 hn1 n2 hn2]
        _ = x ^ r2 * (x ^ r1 * n2) * n1 := by group
        _ = x ^ r2 * (n2 * x ^ r1) * n1 := by rw [hxr_comm r1 n2 hn2]
        _ = (x ^ r2 * n2) * (x ^ r1 * n1) := by group
    have hbaN : b⁻¹ * a ∉ N := fun h => habN (by
      have hinv : a⁻¹ * b ∈ N := by
        have := N.inv_mem h; simpa [mul_inv_rev] using this
      exact hinv)
    exact cycle_of_order_three_triple hodd ha1 hb1 hab hnc
      (hpow3 a haN) (hpow3 b hbN) (hpow3 (b⁻¹ * a) hbaN)

/-- Nilpotent odd-order non-class-2 cubic Haar graph core (`|G| ≥ 55`, class `≥ 3`,
no generator or ratio in an abelian normal subgroup, not an order-3 triple). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G),
    Subgroup.closure ({a, b} : Set G) = ⊤ →
    Group.IsNilpotent G → Odd (Nat.card G) → 55 ≤ Nat.card G →
    a ≠ 1 → b ≠ 1 → a ≠ b → a * b ≠ b * a →
    a * b * a⁻¹ * b⁻¹ ∉ Subgroup.center G →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) →
      a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    ¬ (a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ (b⁻¹ * a) ^ 3 = 1) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

/-- Non-nilpotent odd-order cubic Haar graph core (`|G| ≥ 55`, non-class-2,
no generator or ratio in an abelian normal subgroup, not an order-3 triple). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G),
    Subgroup.closure ({a, b} : Set G) = ⊤ →
    ¬ Group.IsNilpotent G → Odd (Nat.card G) → 55 ≤ Nat.card G →
    a ≠ 1 → b ≠ 1 → a ≠ b → a * b ≠ b * a →
    a * b * a⁻¹ * b⁻¹ ∉ Subgroup.center G →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) →
      a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    ¬ (a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ (b⁻¹ * a) ^ 3 = 1) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 G _ _ a b hgen hodd h21 ha1 hb1 hab hnc
  by_cases hcent : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G
  · exact cycle_of_nilpotent_class2 hodd hb1 hnc hcent
  by_cases habN : ∃ N : Subgroup G, N.Normal ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
      (a ∈ N ∨ b ∈ N ∨ a⁻¹ * b ∈ N)
  · obtain ⟨N, hNn, hNab, hmem⟩ := habN
    exact cycle_of_mem_abelian_normal hodd ha1 hb1 hab hnc hNn hNab hmem
  by_cases h3 : a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ (b⁻¹ * a) ^ 3 = 1
  · exact cycle_of_order_three_triple hodd ha1 hb1 hab hnc h3.1 h3.2.1 h3.2.2
  by_cases h55 : 55 ≤ Nat.card G
  · have hnoN : ∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) →
        a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N := by
      intro N hNn hNab
      by_contra h
      push Not at h
      exact habN ⟨N, hNn, hNab, by tauto⟩
    by_cases hnilp : Group.IsNilpotent G
    · exact h1 G a b hgen hnilp hodd h55 ha1 hb1 hab hnc hcent hnoN h3
    · exact h2 G a b hgen hnilp hodd h55 ha1 hb1 hab hnc hcent hnoN h3
  · -- Eliminate all odd orders 21 ≤ |G| < 55:
    have ⟨m, hm⟩ := hodd
    have hm_lo : 10 ≤ m := by omega
    have hm_hi : m ≤ 26 := by omega
    interval_cases m
    · exact cycle_of_card_three_mul_prime hodd (by decide : Nat.Prime 7) (by omega) (by omega) ha1 hb1 hab hnc
    · exact absurd (mul_comm_of_card_prime (p := 23) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime_sq (p := 5) (by decide) (by omega) a b) hnc
    · exact absurd (center_comm_of_card_prime_cube (p := 3) (by decide) (by omega) a b) hcent
    · exact absurd (mul_comm_of_card_prime (p := 29) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime (p := 31) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_pq_not_dvd (p := 3) (q := 11) (by decide) (by decide) (by omega) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_pq_not_dvd (p := 5) (q := 7) (by decide) (by decide) (by omega) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime (p := 37) (by decide) (by omega) a b) hnc
    · exact cycle_of_card_three_mul_prime hodd (by decide : Nat.Prime 13) (by omega) (by omega) ha1 hb1 hab hnc
    · exact absurd (mul_comm_of_card_prime (p := 41) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime (p := 43) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_45 (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime (p := 47) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime_sq (p := 7) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_pq_not_dvd (p := 3) (q := 17) (by decide) (by decide) (by omega) (by decide) (by omega) a b) hnc
    · exact absurd (mul_comm_of_card_prime (p := 53) (by decide) (by omega) a b) hnc

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
