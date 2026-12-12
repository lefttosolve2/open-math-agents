import OMAReductions.R_arxiv_1905_08683_R1
import Mathlib

/-!
# Proof of OMA.R_arxiv_1905_08683_R1.H1 (Moews 1992 / Snevily-Foster 2000 Tree-Product Theorem)

We prove that `pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H` whenever `G` is a
finite connected graph with Chung's 2-pebbling property and `H` is a finite tree.

The proof proceeds by strong induction on `Fintype.card W` using simultaneous leaf-trimming of
the rooted tree `(H, r_H)`: deleting all non-root leaves `L` gives a smaller tree `H'`, with
`M(H, r_H) = 2 * M(H', r_H) + |L| - 1`.
-/

namespace OMA.P_arxiv_1905_08683_R1_H1

open OMA.S_arxiv_1905_08683 OMA.R_arxiv_1905_08683_R1

private def SolvableK {V : Type} (G : SimpleGraph V) (D : V → ℕ) (r : V) (k : ℕ) : Prop :=
  ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ k ≤ D' r

open Classical in
private def HasTwoPebblingProperty {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (D : V → ℕ) (r : V),
    2 * pebblingNumber G + 1 ≤
      (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
    SolvableK G D r 2

private lemma move_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Move G D D') : Move G (fun v => D v + E v) (fun v => D' v + E v) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨u, v, huv, by dsimp only; omega, fun w => ?_⟩
  have hw := hupd w
  dsimp only
  omega

private lemma moves_add_right {V : Type} {G : SimpleGraph V} {D D' E : V → ℕ}
    (h : Relation.ReflTransGen (Move G) D D') :
    Relation.ReflTransGen (Move G) (fun v => D v + E v) (fun v => D' v + E v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (move_add_right hstep)

private lemma moves_add {V : Type} {G : SimpleGraph V} {D₁ D₁' D₂ D₂' : V → ℕ}
    (h₁ : Relation.ReflTransGen (Move G) D₁ D₁')
    (h₂ : Relation.ReflTransGen (Move G) D₂ D₂') :
    Relation.ReflTransGen (Move G) (fun v => D₁ v + D₂ v) (fun v => D₁' v + D₂' v) := by
  have ha := moves_add_right (E := D₂) h₁
  have hb := moves_add_right (E := D₁') h₂
  have hcomm1 : (fun v => D₁' v + D₂ v) = (fun v => D₂ v + D₁' v) := by
    funext v; exact Nat.add_comm _ _
  have hcomm2 : (fun v => D₂' v + D₁' v) = (fun v => D₁' v + D₂' v) := by
    funext v; exact Nat.add_comm _ _
  rw [hcomm1] at ha
  rw [hcomm2] at hb
  exact ha.trans hb

private lemma solvableK_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k : ℕ}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : SolvableK G D₁ r k) : SolvableK G D₂ r k := by
  rcases h with ⟨D₁', hm, hk⟩
  let E : V → ℕ := fun v => D₂ v - D₁ v
  have hsum : (fun v => D₁ v + E v) = D₂ := by
    funext v; dsimp only [E]; exact Nat.add_sub_of_le (hle v)
  refine ⟨fun v => D₁' v + E v, ?_, by dsimp only; omega⟩
  rw [← hsum]
  exact moves_add_right hm

private lemma solvable_mono {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V}
    (hle : ∀ v, D₁ v ≤ D₂ v) (h : Solvable G D₁ r) : Solvable G D₂ r :=
  solvableK_mono hle h

private lemma solvableK_add {V : Type} {G : SimpleGraph V} {D₁ D₂ : V → ℕ} {r : V} {k₁ k₂ : ℕ}
    (h₁ : SolvableK G D₁ r k₁) (h₂ : SolvableK G D₂ r k₂) :
    SolvableK G (fun v => D₁ v + D₂ v) r (k₁ + k₂) := by
  rcases h₁ with ⟨D₁', hm₁, hk₁⟩
  rcases h₂ with ⟨D₂', hm₂, hk₂⟩
  exact ⟨fun v => D₁' v + D₂' v, moves_add hm₁ hm₂, by dsimp only; omega⟩

private lemma exists_sub_dist_sum {V : Type} [Fintype V] (E : V → ℕ) (m : ℕ)
    (hm : m ≤ ∑ v : V, E v) :
    ∃ F : V → ℕ, (∀ v, F v ≤ E v) ∧ ∑ v : V, F v = m := by
  classical
  suffices h : ∀ (S : Finset V) (k : ℕ), k ≤ ∑ v ∈ S, E v →
      ∃ F : V → ℕ, (∀ v ∈ S, F v ≤ E v) ∧ (∀ v ∉ S, F v = 0) ∧ ∑ v ∈ S, F v = k by
    obtain ⟨F, hle, _, hsum⟩ := h Finset.univ m hm
    exact ⟨F, fun v => hle v (Finset.mem_univ v), hsum⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    refine ⟨fun _ => 0, by simp, by simp, by simp [hk]⟩
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.sum_insert ha] at hk
    let t := min k (E a)
    have hrem : k - t ≤ ∑ v ∈ s, E v := by omega
    obtain ⟨F, hle, hzero, hsum⟩ := ih (k - t) hrem
    refine ⟨fun v => if v = a then t else F v, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · simp [t]
      · have hne : v ≠ a := fun h => ha (h ▸ hvs)
        simp [hne, hle v hvs]
    · intro v hv
      have hne : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      simp [hne, hzero v hns]
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsub : ∑ v ∈ s, (if v = a then t else F v) = ∑ v ∈ s, F v := by
        apply Finset.sum_congr rfl
        intro v hv
        have hne : v ≠ a := fun h => ha (h ▸ hv)
        simp [hne]
      rw [hsub, hsum]
      omega

private lemma move_single_step {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v)
    (D : V → ℕ) (h2 : 2 ≤ D u) :
    ∃ D' : V → ℕ, Move G D D' ∧
      D' u = D u - 2 ∧ D' v = D v + 1 ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  classical
  have hne : u ≠ v := huv.ne
  let D' : V → ℕ := fun w =>
    if w = u then D u - 2 else if w = v then D v + 1 else D w
  refine ⟨D', ⟨u, v, huv, h2, fun w => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hwu : w = u
    · subst hwu; simp [D', hne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp [D', hwu]
      · simp [D', hwu, hwv]
  · simp [D']
  · simp [D', hne.symm]
  · intro w hwu hwv; simp [D', hwu, hwv]

private lemma move_k_steps {V : Type} {G : SimpleGraph V} (u v : V) (huv : G.Adj u v) :
    ∀ (k : ℕ) (D : V → ℕ), 2 * k ≤ D u →
      ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧
        D' u = D u - 2 * k ∧ D' v = D v + k ∧ ∀ w, w ≠ u → w ≠ v → D' w = D w := by
  intro k
  induction k with
  | zero =>
    intro D _
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro D hk
    obtain ⟨D1, hm1, hu1, hv1, ho1⟩ := move_single_step u v huv D (by omega)
    obtain ⟨D2, hm2, hu2, hv2, ho2⟩ := ih D1 (by omega)
    refine ⟨D2, hm2.head hm1, by omega, by omega, fun w hwu hwv => ?_⟩
    rw [ho2 w hwu hwv, ho1 w hwu hwv]

private lemma solvableK_along_walk {V : Type} {G : SimpleGraph V} {u r : V}
    (w : G.Walk u r) : ∀ (k : ℕ) (D : V → ℕ), k * 2 ^ w.length ≤ D u → SolvableK G D r k := by
  induction w with
  | nil =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_nil, pow_zero, mul_one] at hk
    exact ⟨D, Relation.ReflTransGen.refl, hk⟩
  | @cons x y z hxy w' ih =>
    intro k D hk
    simp only [SimpleGraph.Walk.length_cons, pow_succ] at hk
    obtain ⟨D1, hm1, _, hy1, _⟩ := move_k_steps x y hxy (k * 2 ^ w'.length) D (by linarith)
    obtain ⟨D2, hm2, hz2⟩ := ih k D1 (by omega)
    exact ⟨D2, hm1.trans hm2, hz2⟩

private lemma pebbling_set_nonempty {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ({n : ℕ | ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r}).Nonempty := by
  classical
  let N := Fintype.card V
  refine ⟨N * 2 ^ N, fun D hsum r => ?_⟩
  have hex : ∃ u : V, 2 ^ N ≤ D u := by
    by_contra h
    push Not at h
    have hlt : ∑ v : V, D v < ∑ _v : V, 2 ^ N := by
      apply Finset.sum_lt_sum_of_nonempty
      · have : Nonempty V := hG.nonempty
        exact Finset.univ_nonempty
      · intro v _; exact h v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    dsimp only [N] at hsum hlt
    omega
  obtain ⟨u, hu⟩ := hex
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u r
  let p := w.bypass
  have hp_nodup : p.support.Nodup := w.bypass_isPath.support_nodup
  have hp_len : p.length ≤ N := by
    have h1 := List.Nodup.length_le_card hp_nodup
    have h2 := p.length_support
    omega
  have hpow : 1 * 2 ^ p.length ≤ D u := by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) hp_len) hu
  exact solvableK_along_walk p 1 D hpow

private lemma pebblingNumber_spec {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ D : V → ℕ, ∑ v : V, D v = pebblingNumber G → ∀ r : V, Solvable G D r :=
  Nat.sInf_mem (pebbling_set_nonempty hG)

private lemma pebblingNumber_solvable_of_ge {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {D : V → ℕ} (hge : pebblingNumber G ≤ ∑ v : V, D v) (r : V) :
    Solvable G D r := by
  obtain ⟨F, hle, hsum⟩ := exists_sub_dist_sum D (pebblingNumber G) hge
  exact solvable_mono hle (pebblingNumber_spec hG F hsum r)

private lemma pebblingNumber_le_of_solvable {V : Type} [Fintype V] {G : SimpleGraph V}
    (n : ℕ) (h : ∀ D : V → ℕ, ∑ v : V, D v = n → ∀ r : V, Solvable G D r) :
    pebblingNumber G ≤ n :=
  Nat.sInf_le h

private lemma card_le_pebblingNumber {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨r⟩ := hG.nonempty
  by_contra hlt
  push Not at hlt
  let D : V → ℕ := fun v => if v = r then 0 else 1
  have hsum : ∑ v : V, D v = Fintype.card V - 1 := by
    have hr : D r = 0 := by simp [D]
    have h2 := Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)
    have hrest : ∑ v ∈ Finset.univ.erase r, D v = Fintype.card V - 1 := by
      have : ∑ v ∈ Finset.univ.erase r, D v = ∑ _v ∈ Finset.univ.erase r, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [D, (Finset.mem_erase.mp hv).1]
      rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, smul_eq_mul, mul_one]
    rw [hr, zero_add, hrest] at h2
    exact h2.symm
  have hsol : Solvable G D r := pebblingNumber_solvable_of_ge hG (by omega) r
  rcases hsol with ⟨D', hm, h1⟩
  have hno : ∀ E, ¬ Move G D E := by
    rintro E ⟨u, v, _, h2, _⟩
    have hle1 : D u ≤ 1 := by by_cases h : u = r <;> simp [D, h]
    omega
  rcases Relation.ReflTransGen.cases_head hm with rfl | ⟨y, hy, _⟩
  · simp [D] at h1
  · exact hno y hy

private lemma pebblingNumber_pos {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ pebblingNumber G := by
  have : Nonempty V := hG.nonempty
  exact le_trans Fintype.card_pos (card_le_pebblingNumber hG)

open Classical in
private lemma twoPebbling_implies_evenPebbling {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (h2p : HasTwoPebblingProperty G) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (D : V → ℕ) (r : V),
      2 * k * pebblingNumber G + 1 ≤
        (∑ v : V, D v) + (Finset.univ.filter (fun v : V => 0 < D v)).card →
      SolvableK G D r (2 * k) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ D r hcond
    by_cases hk0 : k = 0
    · subst hk0
      simpa using h2p D r (by simpa using hcond)
    · have hk1 : 1 ≤ k := by omega
      let q := (Finset.univ.filter (fun v : V => 0 < D v)).card
      have hq_le_pi : q ≤ pebblingNumber G :=
        le_trans (by simpa [q] using Finset.card_filter_le Finset.univ (fun v : V => 0 < D v))
          (card_le_pebblingNumber hG)
      have hpi_pos : 1 ≤ pebblingNumber G := pebblingNumber_pos hG
      let A0 : V → ℕ := fun v => if 0 < D v then 1 else 0
      have hA0_le : ∀ v, A0 v ≤ D v := fun v => by dsimp only [A0]; split_ifs with h <;> omega
      have hA0_sum : ∑ v : V, A0 v = q := by
        dsimp only [A0, q]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      let E : V → ℕ := fun v => D v - A0 v
      have hE_sum : ∑ v : V, E v + q = ∑ v : V, D v := by
        rw [← hA0_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hA0_le v)
      have hneed : 2 * pebblingNumber G + 1 - 2 * q ≤ ∑ v : V, E v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      obtain ⟨F, hF_le, hF_sum⟩ := exists_sub_dist_sum E (2 * pebblingNumber G + 1 - 2 * q) hneed
      let A : V → ℕ := fun v => A0 v + F v
      let B : V → ℕ := fun v => D v - A v
      have hA_le : ∀ v, A v ≤ D v := fun v => by
        have := hA0_le v; have := hF_le v; dsimp only [A, E] at *; omega
      have hAB : (fun v => A v + B v) = D := funext fun v => Nat.add_sub_of_le (hA_le v)
      have hA_sum : ∑ v : V, A v = 2 * pebblingNumber G + 1 - q := by
        dsimp only [A]; rw [Finset.sum_add_distrib, hA0_sum, hF_sum]; omega
      have hA_q : q ≤ (Finset.univ.filter (fun v : V => 0 < A v)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have : A0 v = 1 := by simp [A0, hv]
        dsimp only [A]; omega
      have hA_sol : SolvableK G A r 2 := h2p A r (by omega)
      have hB_sum : ∑ v : V, B v + ∑ v : V, A v = ∑ v : V, D v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hA_le v)
      have hB_ge : 2 * k * pebblingNumber G ≤ ∑ v : V, B v := by
        have h1 : 2 * (k + 1) * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := hcond
        have h2 : 2 * k * pebblingNumber G + 2 * pebblingNumber G + 1 ≤ (∑ v : V, D v) + q := by
          linarith
        omega
      have hB_pos : 0 < ∑ v : V, B v := by
        have : 2 ≤ 2 * k * pebblingNumber G := by nlinarith
        omega
      have hB_q : 1 ≤ (Finset.univ.filter (fun v : V => 0 < B v)).card := by
        obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v : V, B v ≠ 0)
        exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by omega⟩⟩
      have hB_sol : SolvableK G B r (2 * k) := ih hk1 B r (by omega)
      have htot := solvableK_add hA_sol hB_sol
      rw [hAB] at htot
      have heq : 2 + 2 * k = 2 * (k + 1) := by omega
      rwa [heq] at htot

open Classical in
private lemma move_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {D D' : V → ℕ} (E : V × W → ℕ)
    (hmatch : ∀ v, E (v, w₀) = D v) (h : Move G D D') :
    Move (G □ H) E (fun p => if p.2 = w₀ then D' p.1 else E p) := by
  rcases h with ⟨u, v, huv, h2, hupd⟩
  refine ⟨(u, w₀), (v, w₀), SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩), ?_, fun p => ?_⟩
  · rw [hmatch u]; exact h2
  · rcases p with ⟨x, y⟩
    by_cases hy : y = w₀
    · subst hy
      simp only [ite_true, Prod.mk.injEq, and_true, hmatch x]
      exact hupd x
    · simp only [hy, ite_false, Prod.mk.injEq, and_false, add_zero]

open Classical in
private lemma moves_box_left {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (w₀ : W) {D D' : V → ℕ} (h : Relation.ReflTransGen (Move G) D D') :
    ∀ (E : V × W → ℕ), (∀ v, E (v, w₀) = D v) →
      Relation.ReflTransGen (Move (G □ H)) E (fun p => if p.2 = w₀ then D' p.1 else E p) := by
  induction h with
  | refl =>
    intro E hmatch
    have heq : (fun p : V × W => if p.2 = w₀ then D p.1 else E p) = E := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀
      · subst hy; simp [hmatch x]
      · simp [hy]
    rw [heq]
  | @tail b c h1 h2 ih =>
    intro E hmatch
    have hfirst := ih E hmatch
    let E1 : V × W → ℕ := fun p => if p.2 = w₀ then b p.1 else E p
    have hstep := move_box_left (H := H) w₀ E1 (fun v => by simp [E1]) h2
    have heq : (fun p : V × W => if p.2 = w₀ then c p.1 else E1 p) =
        (fun p : V × W => if p.2 = w₀ then c p.1 else E p) := by
      funext ⟨x, y⟩
      by_cases hy : y = w₀
      · subst hy; simp
      · simp [E1, hy]
    rw [heq] at hstep
    exact hfirst.tail hstep

private lemma transfer_slice_pairs {V W : Type} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {w₁ w₂ : W} (hadj : H.Adj w₁ w₂)
    (D : V × W → ℕ) :
    ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
      (∀ v, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
      (∀ v, D' (v, w₁) = D (v, w₁) % 2) ∧
      (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) := by
  classical
  suffices h : ∀ (S : Finset V),
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
        (∀ v ∈ S, D' (v, w₂) = D (v, w₂) + D (v, w₁) / 2) ∧
        (∀ v ∈ S, D' (v, w₁) = D (v, w₁) % 2) ∧
        (∀ v ∉ S, D' (v, w₂) = D (v, w₂) ∧ D' (v, w₁) = D (v, w₁)) ∧
        (∀ v w, w ≠ w₁ → w ≠ w₂ → D' (v, w) = D (v, w)) by
    obtain ⟨D', hm, h2, h1, _, ho⟩ := h Finset.univ
    exact ⟨D', hm, fun v => h2 v (Finset.mem_univ v), fun v => h1 v (Finset.mem_univ v), ho⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨D, Relation.ReflTransGen.refl, by simp, by simp, by simp, fun _ _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨D1, hm1, h2_1, h1_1, hout1, ho1⟩ := ih
    have ha_eq := hout1 a ha
    obtain ⟨D2, hm2, ha1, ha2, ho2⟩ := move_k_steps (G := G □ H) (a, w₁) (a, w₂)
      (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)) (D (a, w₁) / 2) D1 (by omega)
    refine ⟨D2, hm1.trans hm2, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev]), h2_1 v hvs]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · omega
      · have hnev : v ≠ a := fun h => ha (h ▸ hvs)
        rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev]), h1_1 v hvs]
    · intro v hv
      have hnev : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hns : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      exact ⟨by rw [ho2 (v, w₂) (by simp [hnev]) (by simp [hnev])]; exact (hout1 v hns).1,
        by rw [ho2 (v, w₁) (by simp [hnev]) (by simp [hnev])]; exact (hout1 v hns).2⟩
    · intro v w hw1 hw2
      rw [ho2 (v, w) (by simp [hw1]) (by simp [hw2]), ho1 v w hw1 hw2]

open Classical in
private lemma transfer_leaves_pairs {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (L : Finset W) (par : W → W)
    (hadj : ∀ u ∈ L, H.Adj u (par u)) (hout : ∀ u ∈ L, par u ∉ L) :
    ∀ (S : Finset W), S ⊆ L → ∀ (D : V × W → ℕ),
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
        (∀ u ∈ L, u ∉ S → ∀ v, D' (v, u) = D (v, u)) ∧
        ∑ w ∈ Finset.univ.filter (fun w : W => w ∉ L), ∑ v : V, D' (v, w) =
          (∑ w ∈ Finset.univ.filter (fun w : W => w ∉ L), ∑ v : V, D (v, w)) +
            ∑ u ∈ S, ∑ v : V, D (v, u) / 2 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ D
    exact ⟨D, Relation.ReflTransGen.refl, fun _ _ _ _ => rfl, by simp⟩
  | @insert a s ha ih =>
    intro hsub D
    have haL : a ∈ L := hsub (Finset.mem_insert_self a s)
    have hsL : s ⊆ L := Finset.Subset.trans (Finset.subset_insert a s) hsub
    obtain ⟨D1, hm1, hkeep1, hsum1⟩ := ih hsL D
    obtain ⟨D2, hm2, hpar2, _, ho2⟩ := transfer_slice_pairs (G := G) (hadj a haL) D1
    refine ⟨D2, hm1.trans hm2, ?_, ?_⟩
    · intro u huL hu_ns v
      have hua : u ≠ a := fun h => hu_ns (Finset.mem_insert.mpr (Or.inl h))
      have hup : u ≠ par a := fun h => hout a haL (h ▸ huL)
      have huns : u ∉ s := fun h => hu_ns (Finset.mem_insert.mpr (Or.inr h))
      rw [ho2 v u hua hup, hkeep1 u huL huns v]
    · let R := Finset.univ.filter (fun w : W => w ∉ L)
      have hparR : par a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout a haL⟩
      have hstep : ∀ w ∈ R, (∑ v : V, D2 (v, w)) =
          (∑ v : V, D1 (v, w)) + if w = par a then ∑ v : V, D1 (v, a) / 2 else 0 := by
        intro w hwR
        have hwL : w ∉ L := (Finset.mem_filter.mp hwR).2
        have hwa : w ≠ a := fun h => hwL (h ▸ haL)
        by_cases hwp : w = par a
        · subst hwp; simp [hpar2, Finset.sum_add_distrib]
        · simp only [hwp, ite_false, add_zero]
          exact Finset.sum_congr rfl fun v _ => ho2 v w hwa hwp
      have hRsum : ∑ w ∈ R, ∑ v : V, D2 (v, w) =
          (∑ w ∈ R, ∑ v : V, D1 (v, w)) + ∑ v : V, D1 (v, a) / 2 := by
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' R (par a), if_pos hparR]
      have ha_eq : ∑ v : V, D1 (v, a) / 2 = ∑ v : V, D (v, a) / 2 :=
        Finset.sum_congr rfl fun v _ => by rw [hkeep1 a haL ha v]
      rw [Finset.sum_insert ha]
      change ∑ w ∈ R, ∑ v : V, D2 (v, w) = _
      rw [hRsum, ha_eq, hsum1]
      omega

open Classical in
private lemma push_leaves_even {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (h2p : HasTwoPebblingProperty G)
    (rG : V) (L : Finset W) (par : W → W)
    (hadj : ∀ u ∈ L, H.Adj u (par u)) (hout : ∀ u ∈ L, par u ∉ L)
    (k : W → ℕ) :
    ∀ (S : Finset W), S ⊆ L → ∀ (D : V × W → ℕ),
      (∀ u ∈ S, 1 ≤ k u → 2 * k u * pebblingNumber G + 1 ≤
        (∑ v : V, D (v, u)) + (Finset.univ.filter (fun v : V => 0 < D (v, u))).card) →
      ∃ D' : V × W → ℕ, Relation.ReflTransGen (Move (G □ H)) D D' ∧
        (∀ u ∈ L, u ∉ S → ∀ v, D' (v, u) = D (v, u)) ∧
        (∑ w ∈ Finset.univ.filter (fun w : W => w ∉ L), D (rG, w)) + ∑ u ∈ S, k u ≤
          ∑ w ∈ Finset.univ.filter (fun w : W => w ∉ L), D' (rG, w) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ D _
    exact ⟨D, Relation.ReflTransGen.refl, fun _ _ _ _ => rfl, by simp⟩
  | @insert a s ha ih =>
    intro hsub D hk
    have haL : a ∈ L := hsub (Finset.mem_insert_self a s)
    have hsL : s ⊆ L := Finset.Subset.trans (Finset.subset_insert a s) hsub
    obtain ⟨D1, hm1, hkeep1, hsum1⟩ := ih hsL D (fun u hu => hk u (Finset.mem_insert_of_mem hu))
    let R := Finset.univ.filter (fun w : W => w ∉ L)
    by_cases hka : k a = 0
    · refine ⟨D1, hm1, ?_, ?_⟩
      · intro u huL hu_ns v
        exact hkeep1 u huL (fun h => hu_ns (Finset.mem_insert_of_mem h)) v
      · rw [Finset.sum_insert ha, hka, zero_add]; exact hsum1
    · have hka1 : 1 ≤ k a := by omega
      have hcond := hk a (Finset.mem_insert_self a s) hka1
      have hD1a : ∀ v, D1 (v, a) = D (v, a) := fun v => hkeep1 a haL ha v
      obtain ⟨Da', hma, hge⟩ := twoPebbling_implies_evenPebbling hG h2p (k a) hka1
        (fun v => D (v, a)) rG hcond
      have hbox := moves_box_left (H := H) a hma D1 hD1a
      let D2 : V × W → ℕ := fun p => if p.2 = a then Da' p.1 else D1 p
      obtain ⟨D3, hm3, _, hpar3, ho3⟩ := move_k_steps (G := G □ H) (rG, a) (rG, par a)
        (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj a haL, rfl⟩)) (k a) D2 (by simp [D2, hge])
      refine ⟨D3, (hm1.trans hbox).trans hm3, ?_, ?_⟩
      · intro u huL hu_ns v
        have hua : u ≠ a := fun h => hu_ns (Finset.mem_insert.mpr (Or.inl h))
        have hup : u ≠ par a := fun h => hout a haL (h ▸ huL)
        have huns : u ∉ s := fun h => hu_ns (Finset.mem_insert.mpr (Or.inr h))
        rw [ho3 (v, u) (by simp [hua]) (by simp [hup])]
        simp only [D2, hua, ite_false]
        exact hkeep1 u huL huns v
      · have hparR : par a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout a haL⟩
        have hstep : ∀ w ∈ R, D3 (rG, w) = D1 (rG, w) + if w = par a then k a else 0 := by
          intro w hwR
          have hwL : w ∉ L := (Finset.mem_filter.mp hwR).2
          have hwa : w ≠ a := fun h => hwL (h ▸ haL)
          by_cases hwp : w = par a
          · subst hwp; simp [hpar3, D2, hwa]
          · simp only [hwp, ite_false, add_zero]
            rw [ho3 (rG, w) (by simp [hwa]) (by simp [hwp])]
            simp [D2, hwa]
        have hRsum : ∑ w ∈ R, D3 (rG, w) = (∑ w ∈ R, D1 (rG, w)) + k a := by
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_ite_eq' R (par a), if_pos hparR]
        rw [Finset.sum_insert ha]
        change (∑ w ∈ R, D (rG, w)) + (k a + ∑ u ∈ s, k u) ≤ ∑ w ∈ R, D3 (rG, w)
        change (∑ w ∈ R, D (rG, w)) + ∑ u ∈ s, k u ≤ ∑ w ∈ R, D1 (rG, w) at hsum1
        rw [hRsum]
        omega

open Classical in
private noncomputable def nonrootLeaves {W : Type} [Fintype W] (H : SimpleGraph W) (r : W) : Finset W :=
  Finset.univ.filter (fun u => u ≠ r ∧ (Finset.univ.filter (H.Adj u)).card = 1)

open Classical in
private lemma tree_path_length_eq_dist {W : Type} {H : SimpleGraph W} (hH : H.IsTree)
    {a b : W} (p : H.Walk a b) (hp : p.IsPath) : p.length = H.dist a b := by
  have hle : H.dist a b ≤ p.length := SimpleGraph.dist_le p
  obtain ⟨w, hw⟩ := hH.connected.exists_walk_length_eq_dist a b
  have huniq := hH.existsUnique_path a b
  have heq : w.bypass = p := huniq.unique w.bypass_isPath hp
  have hlen : p.length ≤ w.length := heq ▸ w.length_bypass_le_length
  omega

open Classical in
private lemma nonrootLeaves_nonempty {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (hcard : 2 ≤ Fintype.card W) (r : W) :
    (nonrootLeaves H r).Nonempty := by
  have hne_univ : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun w => H.dist w r) hne_univ
  have hex_ne : ∃ w : W, w ≠ r := by
    by_contra h
    push Not at h
    have : Subsingleton W := ⟨fun a b => by rw [h a, h b]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨w0, hw0⟩ := hex_ne
  have hdist_pos : 0 < H.dist w0 r := by
    have hne : H.dist w0 r ≠ 0 := by
      intro hz
      exact hw0 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
        (not_not.mpr (hH.connected w0 r)))
    omega
  have hu_dist_pos : 0 < H.dist u r := lt_of_lt_of_le hdist_pos (hu_max w0 (Finset.mem_univ w0))
  have hur : u ≠ r := by
    intro h; subst h; simp at hu_dist_pos
  obtain ⟨p, hp, _⟩ := hH.existsUnique_path u r
  cases p with
  | nil => exact absurd rfl hur
  | @cons _ v _ huv q =>
    have hq_path : q.IsPath := hp.of_cons
    have hu_not_q : u ∉ q.support := by
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have huniq_nb : ∀ w : W, H.Adj u w → w = v := by
      intro w huw
      by_contra hwv
      have hw_not_q : w ∉ q.support := by
        intro hwq
        let p1 : H.Walk u w := SimpleGraph.Walk.cons huv (q.takeUntil w hwq)
        have hp1_path : p1.IsPath := by
          refine SimpleGraph.Walk.IsPath.cons (hq_path.takeUntil hwq) ?_
          intro hu_in
          exact hu_not_q (SimpleGraph.Walk.support_takeUntil_subset_support q hwq hu_in)
        let p2 : H.Walk u w := SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil
        have hp2_path : p2.IsPath := by
          refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
          simp [huw.ne]
        have heq := (hH.existsUnique_path u w).unique hp1_path hp2_path
        have hlen := congrArg SimpleGraph.Walk.length heq
        simp only [p1, p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
        have hnil : (q.takeUntil w hwq).length = 0 := by omega
        exact hwv (SimpleGraph.Walk.eq_of_length_eq_zero hnil).symm
      have hw_not_p : w ∉ (SimpleGraph.Walk.cons huv q).support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨huw.ne.symm, hw_not_q⟩
      let pw : H.Walk w r := SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons huv q)
      have hpw_path : pw.IsPath := SimpleGraph.Walk.IsPath.cons hp hw_not_p
      have hdw := tree_path_length_eq_dist hH pw hpw_path
      have hdu := tree_path_length_eq_dist hH (SimpleGraph.Walk.cons huv q) hp
      have hle := hu_max w (Finset.mem_univ w)
      simp only [pw, SimpleGraph.Walk.length_cons] at hdw hdu
      omega
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hur, ?_⟩⟩
    have hfilt : Finset.univ.filter (H.Adj u) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq_nb w, fun h => h ▸ huv⟩
    rw [hfilt, Finset.card_singleton]

open Classical in
private lemma leaf_unique_neighbor {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) {u : W} (hu : u ∈ nonrootLeaves H r) :
    ∃ v : W, H.Adj u v ∧ (∀ w, H.Adj u w → w = v) ∧ v ∉ nonrootLeaves H r := by
  have hu' := Finset.mem_filter.mp hu
  have hur : u ≠ r := hu'.2.1
  have hcard1 : (Finset.univ.filter (H.Adj u)).card = 1 := hu'.2.2
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
  have huv : H.Adj u v := by
    have : v ∈ Finset.univ.filter (H.Adj u) := by rw [hv]; exact Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp this).2
  have huniq : ∀ w, H.Adj u w → w = v := by
    intro w huw
    have : w ∈ Finset.univ.filter (H.Adj u) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩
    rw [hv, Finset.mem_singleton] at this
    exact this
  have hv_notL : v ∉ nonrootLeaves H r := by
    intro hvL
    have hvL' := Finset.mem_filter.mp hvL
    have hvr : v ≠ r := hvL'.2.1
    have hvcard : (Finset.univ.filter (H.Adj v)).card = 1 := hvL'.2.2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hvcard
    have hu_in : u ∈ Finset.univ.filter (H.Adj v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm⟩
    rw [hz, Finset.mem_singleton] at hu_in
    subst hu_in
    have hv_uniq : ∀ w, H.Adj v w → w = u := by
      intro w hvw
      have : w ∈ Finset.univ.filter (H.Adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
      rw [hz, Finset.mem_singleton] at this
      exact this
    obtain ⟨p, hp, _⟩ := hH.existsUnique_path u r
    cases p with
    | nil => exact hur rfl
    | @cons _ x _ hux q =>
      have hxv : x = v := huniq x hux
      subst hxv
      cases q with
      | nil => exact hvr rfl
      | @cons _ y _ hvy q' =>
        have hyu : y = u := hv_uniq y hvy
        subst hyu
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support q'))
  exact ⟨v, huv, huniq, hv_notL⟩

open Classical in
private lemma induced_tree_remove_leaves {W : Type} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) (r : W) :
    (H.induce {w : W | w ∉ nonrootLeaves H r}).IsTree := by
  let S : Set W := {w : W | w ∉ nonrootLeaves H r}
  have hrS : r ∈ S := by
    simp only [S, nonrootLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact h.1 rfl
  constructor
  · have : Nonempty S := ⟨⟨r, hrS⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨p, hp, _⟩ := hH.existsUnique_path x.val y.val
    suffices h : ∀ {a b : W} (q : H.Walk a b), q.IsPath → a ∈ S → b ∈ S →
        ∀ z ∈ q.support, z ∈ S by
      have hmem : ∀ z ∈ p.support, z ∈ S := h p hp x.property y.property
      exact ⟨p.induce S hmem⟩
    intro a b q hq ha hb z hz
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | @cons a1 a2 b1 ha12 q' ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · cases q' with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
          exact hz' ▸ hb
        | @cons _ a3 _ ha23 q'' =>
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          have ha1_ne_a3 : a1 ≠ a3 :=
            fun h => hnd.1.2 (h ▸ SimpleGraph.Walk.start_mem_support q'')
          have ha2S : a2 ∈ S := by
            simp only [S, nonrootLeaves, Finset.mem_filter, Finset.mem_univ,
              true_and, not_and]
            intro _ hcard1
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
            have h1 : a1 ∈ Finset.univ.filter (H.Adj a2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a1, ha12.symm⟩
            have h3 : a3 ∈ Finset.univ.filter (H.Adj a2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a3, ha23⟩
            rw [hv, Finset.mem_singleton] at h1 h3
            exact ha1_ne_a3 (h1.trans h3.symm)
          exact ih hq.of_cons ha2S hb hz'
  · intro x c hc
    let e : H.induce S ↪g H := SimpleGraph.Embedding.induce S
    have hcyc : (c.map e.toHom).IsCycle := hc.map e.injective
    exact hH.isAcyclic (c.map e.toHom) hcyc

open Classical in
private lemma leaf_of_trimmed_has_child {W : Type} [Fintype W] {H : SimpleGraph W}
    (_hH : H.IsTree) (r : W) :
    let L := nonrootLeaves H r
    let H' := H.induce {w : W | w ∉ L}
    ∀ w : {w : W // w ∉ L}, w.val ≠ r →
      (Finset.univ.filter (H'.Adj w)).card = 1 →
      ∃ u ∈ L, H.Adj u w.val := by
  intro L H' w hwr hcard1
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (H.Adj w.val) =
      (Finset.univ.filter (H'.Adj w)).image Subtype.val := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hwx
      have hx_notL : x ∉ L := fun hxL => hno x hxL hwx.symm
      exact ⟨⟨x, hx_notL⟩, hwx, rfl⟩
    · rintro ⟨⟨x', _⟩, hwx', rfl⟩
      exact hwx'
  have hdeg1 : (Finset.univ.filter (H.Adj w.val)).card = 1 := by
    rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective, hcard1]
  have hwL : w.val ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ w.val, hwr, hdeg1⟩
  exact w.property hwL

open Classical in
private lemma moves_lift_induce {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set W) {D' E' : V × S → ℕ}
    (h : Relation.ReflTransGen (Move (G □ H.induce S)) D' E') :
    ∀ (D : V × W → ℕ), (∀ p : V × S, D (p.1, p.2.val) = D' p) →
      Relation.ReflTransGen (Move (G □ H)) D
        (fun p => if hp : p.2 ∈ S then E' (p.1, ⟨p.2, hp⟩) else D p) := by
  induction h with
  | refl =>
    intro D hmatch
    have heq : (fun p : V × W => if hp : p.2 ∈ S then D' (p.1, ⟨p.2, hp⟩) else D p) = D := by
      funext ⟨v, w⟩
      by_cases hw : w ∈ S
      · simp only [dif_pos hw]; exact (hmatch (v, ⟨w, hw⟩)).symm
      · simp only [dif_neg hw]
    rw [heq]
  | @tail b c _ hstep ih =>
    intro D hmatch
    have hfirst := ih D hmatch
    let D1 : V × W → ℕ := fun p => if hp : p.2 ∈ S then b (p.1, ⟨p.2, hp⟩) else D p
    let D2 : V × W → ℕ := fun p => if hp : p.2 ∈ S then c (p.1, ⟨p.2, hp⟩) else D p
    have hm : Move (G □ H) D1 D2 := by
      rcases hstep with ⟨⟨v1, ⟨w1, hw1⟩⟩, ⟨v2, ⟨w2, hw2⟩⟩, hadj, h2, hupd⟩
      have hadj' : (G □ H).Adj (v1, w1) (v2, w2) := by
        simp only [SimpleGraph.boxProd_adj, SimpleGraph.induce_adj] at hadj ⊢
        rcases hadj with ⟨hG, hW⟩ | ⟨hH, hV⟩
        · exact Or.inl ⟨hG, congrArg Subtype.val hW⟩
        · exact Or.inr ⟨hH, hV⟩
      refine ⟨(v1, w1), (v2, w2), hadj', by simp [D1, hw1, h2], fun ⟨v, w⟩ => ?_⟩
      by_cases hw : w ∈ S
      · have h1 := hupd (v, ⟨w, hw⟩)
        simp only [D1, D2, dif_pos hw]
        have heq1 : ((v, w) = (v1, w1)) ↔ ((v, (⟨w, hw⟩ : S)) = (v1, ⟨w1, hw1⟩)) := by
          simp [Subtype.ext_iff]
        have heq2 : ((v, w) = (v2, w2)) ↔ ((v, (⟨w, hw⟩ : S)) = (v2, ⟨w2, hw2⟩)) := by
          simp [Subtype.ext_iff]
        simpa [heq1, heq2] using h1
      · have hne1 : (v, w) ≠ (v1, w1) := fun h => hw ((Prod.mk.inj h).2 ▸ hw1)
        have hne2 : (v, w) ≠ (v2, w2) := fun h => hw ((Prod.mk.inj h).2 ▸ hw2)
        simp [D1, D2, hw, hne1, hne2]
    exact hfirst.tail hm

open Classical in
private lemma moves_lift_fiber {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set W) (rG : V) {D' E' : Unit × S → ℕ}
    (h : Relation.ReflTransGen (Move ((⊥ : SimpleGraph Unit) □ H.induce S)) D' E') :
    ∀ (D : V × W → ℕ), (∀ w : S, D (rG, w.val) = D' ((), w)) →
      Relation.ReflTransGen (Move (G □ H)) D
        (fun p => if hp : p.1 = rG ∧ p.2 ∈ S then E' ((), ⟨p.2, hp.2⟩) else D p) := by
  induction h with
  | refl =>
    intro D hmatch
    have heq : (fun p : V × W =>
        if hp : p.1 = rG ∧ p.2 ∈ S then D' ((), ⟨p.2, hp.2⟩) else D p) = D := by
      funext ⟨v, w⟩
      by_cases hp : v = rG ∧ w ∈ S
      · simp only [dif_pos hp]
        rcases hp with ⟨rfl, hw⟩
        exact (hmatch ⟨w, hw⟩).symm
      · simp only [dif_neg hp]
    rw [heq]
  | @tail b c _ hstep ih =>
    intro D hmatch
    have hfirst := ih D hmatch
    let D1 : V × W → ℕ := fun p =>
      if hp : p.1 = rG ∧ p.2 ∈ S then b ((), ⟨p.2, hp.2⟩) else D p
    let D2 : V × W → ℕ := fun p =>
      if hp : p.1 = rG ∧ p.2 ∈ S then c ((), ⟨p.2, hp.2⟩) else D p
    have hm : Move (G □ H) D1 D2 := by
      rcases hstep with ⟨⟨⟨⟩, ⟨w1, hw1⟩⟩, ⟨⟨⟩, ⟨w2, hw2⟩⟩, hadj, h2, hupd⟩
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and, false_or,
        SimpleGraph.induce_adj] at hadj
      refine ⟨(rG, w1), (rG, w2), SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj.1, rfl⟩),
        by simp [D1, hw1, h2], fun ⟨v, w⟩ => ?_⟩
      by_cases hp : v = rG ∧ w ∈ S
      · rcases hp with ⟨hv, hw⟩
        subst hv
        have h1 := hupd ((), ⟨w, hw⟩)
        have hcond : v = v ∧ w ∈ S := ⟨rfl, hw⟩
        simp only [D1, D2, dif_pos hcond]
        have heq1 : ((v, w) = (v, w1)) ↔ (((), (⟨w, hw⟩ : S)) = ((), ⟨w1, hw1⟩)) := by
          simp [Subtype.ext_iff]
        have heq2 : ((v, w) = (v, w2)) ↔ (((), (⟨w, hw⟩ : S)) = ((), ⟨w2, hw2⟩)) := by
          simp [Subtype.ext_iff]
        simpa [heq1, heq2] using h1
      · have hne1 : (v, w) ≠ (rG, w1) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hp ⟨rfl, hw1⟩
        have hne2 : (v, w) ≠ (rG, w2) := fun h => by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hp ⟨rfl, hw2⟩
        simp [D1, D2, hp, hne1, hne2]
    exact hfirst.tail hm

private lemma unit_connected : (⊥ : SimpleGraph Unit).Connected :=
  SimpleGraph.Connected.mk fun x y => by cases x; cases y; exact SimpleGraph.Reachable.refl ()

private lemma unit_pebblingNumber : pebblingNumber (⊥ : SimpleGraph Unit) = 1 := by
  have hge := pebblingNumber_pos unit_connected
  have hle : pebblingNumber (⊥ : SimpleGraph Unit) ≤ 1 := by
    apply pebblingNumber_le_of_solvable
    intro D hsum r
    cases r
    have hD : D () = 1 := by simpa [Fintype.sum_unique] using hsum
    exact ⟨D, Relation.ReflTransGen.refl, by change 1 ≤ D (); omega⟩
  omega

open Classical in
private lemma unit_hasTwoPebbling : HasTwoPebblingProperty (⊥ : SimpleGraph Unit) := by
  intro D r hcond
  cases r
  rw [unit_pebblingNumber] at hcond
  have hsum : ∑ v : Unit, D v = D () := Fintype.sum_unique D
  have hq : (Finset.univ.filter (fun v : Unit => 0 < D v)).card ≤ 1 := by
    calc (Finset.univ.filter (fun v : Unit => 0 < D v)).card
        ≤ (Finset.univ : Finset Unit).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  exact ⟨D, Relation.ReflTransGen.refl, by change 2 ≤ D (); omega⟩

open Classical in
private lemma leaf_projection_solvable {W : Type} [Fintype W] {H : SimpleGraph W}
    (L : Finset W) (par : W → W)
    (_hadj : ∀ u ∈ L, H.Adj u (par u))
    (huniq : ∀ u ∈ L, ∀ w, H.Adj u w → w = par u)
    (hout : ∀ u ∈ L, par u ∉ L)
    (r : W) (hr : r ∉ L) :
    let W' := {w : W // w ∉ L}
    let H' := H.induce {w : W | w ∉ L}
    let psi : (W → ℕ) → (W' → ℕ) :=
      fun E w => E w.val + ∑ u ∈ L.filter (fun u => par u = w.val), E u / 2
    ∀ {D : W → ℕ}, Solvable H D r → Solvable H' (psi D) ⟨r, hr⟩ := by
  intro W' H' psi D ⟨Dfinal, hm, h1⟩
  suffices hsim : ∀ {E1 E2 : W → ℕ}, Relation.ReflTransGen (Move H) E1 E2 →
      ∀ F1 : W' → ℕ, (∀ w, psi E1 w ≤ F1 w) →
        ∃ F2 : W' → ℕ, Relation.ReflTransGen (Move H') F1 F2 ∧ ∀ w, psi E2 w ≤ F2 w by
    obtain ⟨Ffinal, hm', hle⟩ := hsim hm (psi D) (fun _ => le_refl _)
    have hfin : 1 ≤ Ffinal ⟨r, hr⟩ := by
      have := hle ⟨r, hr⟩
      dsimp only [psi] at this
      omega
    exact ⟨Ffinal, hm', hfin⟩
  intro E1 E2 hmoves
  induction hmoves with
  | refl =>
    intro F1 hle
    exact ⟨F1, Relation.ReflTransGen.refl, hle⟩
  | @tail B C _ hstep ih =>
    intro F1 hle
    obtain ⟨F2, hm2, hle2⟩ := ih F1 hle
    rcases hstep with ⟨u, v, huv, h2, hupd⟩
    have hne : u ≠ v := huv.ne
    have hBu : C u + 2 = B u := by
      have := hupd u; simp only [ite_true, hne, ite_false, add_zero] at this; exact this
    have hBv : C v = B v + 1 := by
      have := hupd v; simp only [hne.symm, ite_false, add_zero, ite_true] at this; exact this
    have hBo : ∀ x, x ≠ u → x ≠ v → C x = B x := by
      intro x hxu hxv; have := hupd x; simp only [hxu, hxv, ite_false, add_zero] at this; exact this
    by_cases huL : u ∈ L
    · -- u is a leaf, so v = par u ∉ L
      have hv_eq : v = par u := huniq u huL v huv
      subst hv_eq
      refine ⟨F2, hm2, fun w => le_trans ?_ (hle2 w)⟩
      dsimp only [psi]
      by_cases hwu : w.val = par u
      · have hu_in : u ∈ L.filter (fun x => par x = w.val) :=
          Finset.mem_filter.mpr ⟨huL, hwu.symm⟩
        have hsum_eq : ∑ x ∈ L.filter (fun x => par x = w.val), C x / 2 + 1 =
            ∑ x ∈ L.filter (fun x => par x = w.val), B x / 2 := by
          rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ _ hu_in]
          have hrest : ∑ x ∈ (L.filter (fun x => par x = w.val)).erase u, C x / 2 =
              ∑ x ∈ (L.filter (fun x => par x = w.val)).erase u, B x / 2 := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
            have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
            have hxv : x ≠ par u := fun h => hout u huL (h ▸ hxL)
            rw [hBo x hxu hxv]
          rw [hrest]
          omega
        rw [← hwu] at hBv
        omega
      · have hCw : C w.val = B w.val :=
          hBo w.val (fun h => w.property (h ▸ huL)) hwu
        have hsum_eq : ∑ x ∈ L.filter (fun x => par x = w.val), C x / 2 =
            ∑ x ∈ L.filter (fun x => par x = w.val), B x / 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hxu : x ≠ u := fun h => hwu (h ▸ hx'.2).symm
          have hxv : x ≠ par u := fun h => hout u huL (h ▸ hx'.1)
          rw [hBo x hxu hxv]
        rw [hCw, hsum_eq]
    · by_cases hvL : v ∈ L
      · -- u ∉ L, v ∈ L, so u = par v
        have hu_eq : u = par v := huniq v hvL u huv.symm
        subst hu_eq
        refine ⟨F2, hm2, fun w => le_trans ?_ (hle2 w)⟩
        dsimp only [psi]
        by_cases hwu : w.val = par v
        · have hv_in : v ∈ L.filter (fun x => par x = w.val) :=
            Finset.mem_filter.mpr ⟨hvL, hwu.symm⟩
          have hsum_le : ∑ x ∈ L.filter (fun x => par x = w.val), C x / 2 ≤
              (∑ x ∈ L.filter (fun x => par x = w.val), B x / 2) + 1 := by
            rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ _ hv_in]
            have hrest : ∑ x ∈ (L.filter (fun x => par x = w.val)).erase v, C x / 2 =
                ∑ x ∈ (L.filter (fun x => par x = w.val)).erase v, B x / 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
              have hxL : x ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
              have hxu : x ≠ par v := fun h => hout v hvL (h ▸ hxL)
              rw [hBo x hxu hxv]
            rw [hrest]
            omega
          rw [← hwu] at hBu
          omega
        · have hCw : C w.val = B w.val :=
            hBo w.val hwu (fun h => w.property (h ▸ hvL))
          have hsum_eq : ∑ x ∈ L.filter (fun x => par x = w.val), C x / 2 =
              ∑ x ∈ L.filter (fun x => par x = w.val), B x / 2 := by
            apply Finset.sum_congr rfl
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxv : x ≠ v := fun h => hwu (h ▸ hx'.2).symm
            have hxu : x ≠ par v := fun h => hout v hvL (h ▸ hx'.1)
            rw [hBo x hxu hxv]
          rw [hCw, hsum_eq]
      · -- Both u, v ∉ L: simulate the move directly in H'
        let u' : W' := ⟨u, huL⟩
        let v' : W' := ⟨v, hvL⟩
        have hF2u : 2 ≤ F2 u' := by
          have := hle2 u'; dsimp only [psi] at this; change B u + _ ≤ F2 u' at this; omega
        obtain ⟨F3, hm3, hu3, hv3, ho3⟩ := move_single_step (G := H') u' v' huv F2 hF2u
        refine ⟨F3, hm2.tail hm3, fun w => ?_⟩
        have hsum_eq : ∑ x ∈ L.filter (fun x => par x = w.val), C x / 2 =
            ∑ x ∈ L.filter (fun x => par x = w.val), B x / 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxL : x ∈ L := (Finset.mem_filter.mp hx).1
          rw [hBo x (fun h => huL (h ▸ hxL)) (fun h => hvL (h ▸ hxL))]
        have hle_w := hle2 w
        dsimp only [psi] at hle_w ⊢
        rw [hsum_eq]
        by_cases hwu : w = u'
        · subst hwu; rw [hu3]; dsimp only [u'] at hle_w ⊢; omega
        · by_cases hwv : w = v'
          · subst hwv; rw [hv3]; dsimp only [v'] at hle_w ⊢; omega
          · rw [ho3 w hwu hwv]
            have h1 : w.val ≠ u := fun h => hwu (Subtype.ext h)
            have h2' : w.val ≠ v := fun h => hwv (Subtype.ext h)
            rw [hBo w.val h1 h2']
            exact hle_w

open Classical in
private lemma moews_tree_induction :
    ∀ (n : ℕ) (W : Type) [Fintype W], Fintype.card W = n →
      ∀ (H : SimpleGraph W) (rH : W), H.IsTree →
        ∃ M : ℕ, 1 ≤ M ∧
          (∃ D0 : W → ℕ, ∑ w : W, D0 w = M - 1 ∧ ¬ Solvable H D0 rH ∧
            ∀ w : W, 0 < D0 w → w ∈ nonrootLeaves H rH) ∧
          (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
            G.Connected → HasTwoPebblingProperty G →
            ∀ (D : V × W → ℕ) (rG : V),
              M * pebblingNumber G ≤ ∑ p : V × W, D p →
              Solvable (G □ H) D (rG, rH)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hcard H rH hH
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨1, le_refl 1, ?_, ?_⟩
      · refine ⟨fun _ => 0, by simp, ?_, by simp⟩
        rintro ⟨D', hm, h1⟩
        have hno : ∀ E, ¬ Move H (fun _ => 0) E := by rintro E ⟨u, _, _, h2, _⟩; simp at h2
        rcases Relation.ReflTransGen.cases_head hm with rfl | ⟨y, hy, _⟩
        · simp at h1
        · exact hno y hy
      · intro V _ G hG _ D rG hsum
        have hsum_eq : ∑ p : V × W, D p = ∑ v : V, D (v, rH) := by
          rw [Fintype.sum_prod_type_right]
          rw [Finset.sum_eq_single rH]
          · intro w _ hne; exact absurd (Subsingleton.elim w rH) hne
          · intro h; exact absurd (Finset.mem_univ rH) h
        rw [one_mul, hsum_eq] at hsum
        obtain ⟨D0', hm, h1⟩ := pebblingNumber_solvable_of_ge hG hsum rG
        exact ⟨_, moves_box_left (H := H) rH hm D (fun _ => rfl), by simpa using h1⟩
    · have hcard2 : 2 ≤ Fintype.card W := by omega
      let L : Finset W := nonrootLeaves H rH
      have hL_ne : L.Nonempty := nonrootLeaves_nonempty hH hcard2 rH
      have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr hL_ne
      have hr_notL : rH ∉ L := by
        simp only [L, nonrootLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; exact h.1 rfl
      let S : Set W := {w : W | w ∉ L}
      let W' := {w : W // w ∉ L}
      let H' : SimpleGraph W' := H.induce S
      have hH'_tree : H'.IsTree := induced_tree_remove_leaves hH rH
      have hW'_card_lt : Fintype.card W' < n := by
        rw [← hcard]
        have h1 : Fintype.card W' = (Finset.univ.filter (fun w : W => w ∉ L)).card := by
          simpa [W'] using Fintype.card_subtype (fun w : W => w ∉ L)
        have h2 : (Finset.univ.filter (fun w : W => w ∉ L)).card + L.card = Fintype.card W := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun w : W => w ∈ L)
          have hL_eq : Finset.univ.filter (fun w : W => w ∈ L) = L := by ext w; simp
          rw [hL_eq, Finset.card_univ] at this
          omega
        omega
      -- Choose parent function for leaves in L
      let par : W → W := fun u =>
        if hu : u ∈ L then Classical.choose (leaf_unique_neighbor hH rH hu) else rH
      have hpar_adj : ∀ u ∈ L, H.Adj u (par u) := fun u hu => by
        dsimp only [par]; rw [dif_pos hu]
        exact (Classical.choose_spec (leaf_unique_neighbor hH rH hu)).1
      have hpar_uniq : ∀ u ∈ L, ∀ w, H.Adj u w → w = par u := fun u hu => by
        dsimp only [par]; rw [dif_pos hu]
        exact (Classical.choose_spec (leaf_unique_neighbor hH rH hu)).2.1
      have hpar_out : ∀ u ∈ L, par u ∉ L := fun u hu => by
        dsimp only [par]; rw [dif_pos hu]
        exact (Classical.choose_spec (leaf_unique_neighbor hH rH hu)).2.2
      obtain ⟨M', hM'_pos, ⟨D0', hD0'_sum, hD0'_unsolv, hD0'_supp⟩, hIH⟩ :=
        ih (Fintype.card W') hW'_card_lt W' rfl H' ⟨rH, hr_notL⟩ hH'_tree
      let M : ℕ := 2 * M' + L.card - 1
      have hM_pos : 1 ≤ M := by omega
      refine ⟨M, hM_pos, ?_, ?_⟩
      · -- Lower bound witness D0 supported on L
        have hchild_ex : ∀ w : W', 0 < D0' w → ∃ u ∈ L, par u = w.val := by
          intro w hw
          have hwL' := hD0'_supp w hw
          simp only [nonrootLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hwL'
          have hwr : w.val ≠ rH := fun h => hwL'.1 (Subtype.ext h)
          obtain ⟨u, huL, huw⟩ := leaf_of_trimmed_has_child hH rH w hwr hwL'.2
          exact ⟨u, huL, (hpar_uniq u huL w.val huw).symm⟩
        let ch : W' → W := fun w =>
          if hw : 0 < D0' w then Classical.choose (hchild_ex w hw) else rH
        have hch_mem : ∀ w : W', 0 < D0' w → ch w ∈ L := fun w hw => by
          dsimp only [ch]; rw [dif_pos hw]; exact (Classical.choose_spec (hchild_ex w hw)).1
        have hch_par : ∀ w : W', 0 < D0' w → par (ch w) = w.val := fun w hw => by
          dsimp only [ch]; rw [dif_pos hw]; exact (Classical.choose_spec (hchild_ex w hw)).2
        let D0 : W → ℕ := fun x =>
          if hx : x ∈ L then
            let w : W' := ⟨par x, hpar_out x hx⟩
            if 0 < D0' w ∧ x = ch w then 2 * D0' w + 1 else 1
          else 0
        refine ⟨D0, ?_, ?_, ?_⟩
        · -- Sum of D0 equals M - 1
          have hsum_L : ∑ x : W, D0 x = ∑ x ∈ L, D0 x := by
            rw [← Finset.sum_subset (Finset.subset_univ L)]
            intro x _ hx; simp [D0, hx]
          rw [hsum_L]
          let parW : W → W' := fun u =>
            if hu : u ∈ L then ⟨par u, hpar_out u hu⟩ else ⟨rH, hr_notL⟩
          have hpart : ∑ x ∈ L, D0 x =
              ∑ w : W', ∑ x ∈ L.filter (fun u => par u = w.val), D0 x := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := parW)]
            · apply Finset.sum_congr rfl
              intro w _
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext u
              simp only [Finset.mem_filter, parW]
              constructor
              · rintro ⟨huL, heq⟩; exact ⟨huL, by simpa [huL] using congrArg Subtype.val heq⟩
              · rintro ⟨huL, heq⟩; exact ⟨huL, by rw [dif_pos huL]; exact Subtype.ext heq⟩
            · intro u _; exact Finset.mem_univ _
          have hfiber : ∀ w : W',
              ∑ x ∈ L.filter (fun u => par u = w.val), D0 x =
                2 * D0' w + (L.filter (fun u => par u = w.val)).card := by
            intro w
            by_cases hw : 0 < D0' w
            · have hch_in : ch w ∈ L.filter (fun u => par u = w.val) :=
                Finset.mem_filter.mpr ⟨hch_mem w hw, hch_par w hw⟩
              rw [← Finset.add_sum_erase _ _ hch_in]
              have hch_val : D0 (ch w) = 2 * D0' w + 1 := by
                have h1 := hch_mem w hw
                have h2 := hch_par w hw
                have hw_eq : (⟨par (ch w), hpar_out (ch w) h1⟩ : W') = w := Subtype.ext h2
                simp [D0, h1, hw_eq, hw]
              have hrest : ∑ x ∈ (L.filter (fun u => par u = w.val)).erase (ch w), D0 x =
                  ((L.filter (fun u => par u = w.val)).erase (ch w)).card := by
                have : ∀ x ∈ (L.filter (fun u => par u = w.val)).erase (ch w), D0 x = 1 := by
                  intro x hx
                  have hne := (Finset.mem_erase.mp hx).1
                  have hx' := Finset.mem_filter.mp (Finset.mem_erase.mp hx).2
                  have hw_eq : (⟨par x, hpar_out x hx'.1⟩ : W') = w := Subtype.ext hx'.2
                  simp [D0, hx'.1, hw_eq, hne]
                rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
              rw [hch_val, hrest, Finset.card_erase_of_mem hch_in]
              have hcard_pos : 1 ≤ (L.filter (fun u => par u = w.val)).card :=
                Finset.card_pos.mpr ⟨ch w, hch_in⟩
              omega
            · have hw0 : D0' w = 0 := by omega
              have hall1 : ∀ x ∈ L.filter (fun u => par u = w.val), D0 x = 1 := by
                intro x hx
                have hx' := Finset.mem_filter.mp hx
                have hw_eq : (⟨par x, hpar_out x hx'.1⟩ : W') = w := Subtype.ext hx'.2
                simp [D0, hx'.1, hw_eq, hw0]
              rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one, hw0]
              omega
          have hcard_sum : ∑ w : W', (L.filter (fun u => par u = w.val)).card = L.card := by
            have := Finset.sum_fiberwise_of_maps_to
              (s := L) (t := (Finset.univ : Finset W'))
              (g := parW)
              (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
            rw [← this]
            apply Finset.sum_congr rfl
            intro w _
            congr 1
            ext u
            simp only [Finset.mem_filter, parW]
            constructor
            · rintro ⟨huL, heq⟩; exact ⟨huL, by rw [dif_pos huL]; exact Subtype.ext heq⟩
            · rintro ⟨huL, heq⟩; exact ⟨huL, by simpa [huL] using congrArg Subtype.val heq⟩
          rw [hpart, Finset.sum_congr rfl (fun w _ => hfiber w), Finset.sum_add_distrib,
            ← Finset.mul_sum, hD0'_sum, hcard_sum]
          omega
        · -- Unsolvable via leaf_projection_solvable
          intro hsol
          have hproj := leaf_projection_solvable L par hpar_adj hpar_uniq hpar_out rH hr_notL hsol
          have hpsi_eq : (fun w : W' => D0 w.val +
              ∑ u ∈ L.filter (fun u => par u = w.val), D0 u / 2) = D0' := by
            funext w
            have hw0 : D0 w.val = 0 := by simp [D0, w.property]
            rw [hw0, zero_add]
            by_cases hw : 0 < D0' w
            · have hch_in : ch w ∈ L.filter (fun u => par u = w.val) :=
                Finset.mem_filter.mpr ⟨hch_mem w hw, hch_par w hw⟩
              rw [← Finset.add_sum_erase _ _ hch_in]
              have hch_val : D0 (ch w) / 2 = D0' w := by
                have h1 := hch_mem w hw
                have h2 := hch_par w hw
                have hw_eq : (⟨par (ch w), hpar_out (ch w) h1⟩ : W') = w := Subtype.ext h2
                simp [D0, h1, hw_eq, hw]; omega
              have hrest0 : ∑ u ∈ (L.filter (fun u => par u = w.val)).erase (ch w), D0 u / 2 = 0 := by
                apply Finset.sum_eq_zero
                intro u hu
                have hne := (Finset.mem_erase.mp hu).1
                have hu' := Finset.mem_filter.mp (Finset.mem_erase.mp hu).2
                have hw_eq : (⟨par u, hpar_out u hu'.1⟩ : W') = w := Subtype.ext hu'.2
                simp [D0, hu'.1, hw_eq, hne]
              rw [hch_val, hrest0, add_zero]
            · have hwz : D0' w = 0 := by omega
              rw [hwz]
              apply Finset.sum_eq_zero
              intro u hu
              have hu' := Finset.mem_filter.mp hu
              have hw_eq : (⟨par u, hpar_out u hu'.1⟩ : W') = w := Subtype.ext hu'.2
              simp [D0, hu'.1, hw_eq, hwz]
          dsimp only at hproj
          rw [hpsi_eq] at hproj
          exact hD0'_unsolv hproj
        · -- Support of D0 is in L
          intro x hx
          by_contra hxL
          dsimp only [D0] at hx
          rw [dif_neg hxL] at hx
          omega
      · -- Upper bound for any connected 2PP graph G
        intro V _ G hG h2p D rG hsum
        let pi := pebblingNumber G
        have hpi_pos : 1 ≤ pi := pebblingNumber_pos hG
        let R := Finset.univ.filter (fun w : W => w ∉ L)
        have hsplit : ∑ p : V × W, D p =
            (∑ w ∈ R, ∑ v : V, D (v, w)) + ∑ u ∈ L, ∑ v : V, D (v, u) := by
          rw [Fintype.sum_prod_type_right]
          have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun w : W => w ∉ L) (f := fun w => ∑ v : V, D (v, w))
          have hL_eq : Finset.univ.filter (fun w : W => ¬ w ∉ L) = L := by ext w; simp
          rw [hL_eq] at this
          exact this.symm
        let p_rest := ∑ w ∈ R, ∑ v : V, D (v, w)
        let p_u : W → ℕ := fun u => ∑ v : V, D (v, u)
        let q_u : W → ℕ := fun u => (Finset.univ.filter (fun v : V => 0 < D (v, u))).card
        let t_u : W → ℕ := fun u => ∑ v : V, D (v, u) / 2
        have h2t_ge : ∀ u, p_u u ≤ 2 * t_u u + q_u u := by
          intro u
          have hterm : ∀ v : V, D (v, u) ≤ 2 * (D (v, u) / 2) + if 0 < D (v, u) then 1 else 0 :=
            fun v => by split_ifs with h <;> omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
          have hq : ∑ v : V, (if 0 < D (v, u) then 1 else 0) = q_u u := by
            dsimp only [q_u]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hq] at hs
          exact hs
        by_cases hcase : M' * pi ≤ p_rest + ∑ u ∈ L, t_u u
        · -- Case 1: transfer pairs from all leaves u ∈ L to par u, then apply IH on H'
          obtain ⟨D1, hm1, _, hsum1⟩ :=
            transfer_leaves_pairs (G := G) L par hpar_adj hpar_out L (Finset.Subset.refl L) D
          let D1' : V × W' → ℕ := fun p => D1 (p.1, p.2.val)
          have hsum1' : M' * pi ≤ ∑ p : V × W', D1' p := by
            have heq : ∑ p : V × W', D1' p = ∑ w ∈ R, ∑ v : V, D1 (v, w) := by
              rw [Fintype.sum_prod_type_right]
              exact (Finset.sum_subtype R (p := fun w => w ∉ L)
                (fun w => by simp [R]) (fun w => ∑ v : V, D1 (v, w))).symm
            rw [heq, hsum1]
            exact hcase
          obtain ⟨E', hm', h1'⟩ := hIH V G hG h2p D1' rG hsum1'
          have hm_lift := moves_lift_induce (G := G) (H := H) S hm' D1 (fun _ => rfl)
          exact ⟨_, hm1.trans hm_lift, by simpa [hr_notL, S] using h1'⟩
        · -- Case 2: push k_u pebbles from each leaf u ∈ L to (rG, par u), then solve on {rG} × W'
          let k : W → ℕ := fun u => (p_u u + q_u u - 1) / (2 * pi)
          have hk_upper : ∀ u, p_u u + q_u u ≤ 2 * (k u + 1) * pi := by
            intro u
            by_cases hz : p_u u + q_u u = 0
            · simp [hz]
            · have hdiv := Nat.lt_div_mul_add (a := p_u u + q_u u - 1) (b := 2 * pi) (by omega)
              have hmul : (p_u u + q_u u - 1) / (2 * pi) * (2 * pi) + 2 * pi =
                  2 * (k u + 1) * pi := by dsimp only [k]; ring
              omega
          have hk_cond : ∀ u ∈ L, 1 ≤ k u → 2 * k u * pi + 1 ≤ p_u u + q_u u := by
            intro u _ hku
            have hle : k u * (2 * pi) ≤ p_u u + q_u u - 1 :=
              Nat.div_mul_le_self (p_u u + q_u u - 1) (2 * pi)
            have hmul : k u * (2 * pi) = 2 * k u * pi := by ring
            have hpos : 1 ≤ p_u u + q_u u := by
              by_contra h0
              have hz : p_u u + q_u u = 0 := by omega
              simp [k, hz] at hku
            omega
          have hsum_k : M' ≤ ∑ u ∈ L, k u := by
            have hsum_2t : ∑ u ∈ L, p_u u ≤ 2 * (∑ u ∈ L, t_u u) + ∑ u ∈ L, q_u u := by
              have hs := Finset.sum_le_sum (s := L) (fun u _ => h2t_ge u)
              rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
              exact hs
            have hsum_ku : (∑ u ∈ L, p_u u) + ∑ u ∈ L, q_u u ≤
                2 * (∑ u ∈ L, k u) * pi + 2 * L.card * pi := by
              have hs := Finset.sum_le_sum (s := L) (fun u _ => hk_upper u)
              rw [Finset.sum_add_distrib] at hs
              have hrhs : ∑ u ∈ L, 2 * (k u + 1) * pi =
                  2 * (∑ u ∈ L, k u) * pi + 2 * L.card * pi := by
                have h1 : ∀ u ∈ L, 2 * (k u + 1) * pi = 2 * k u * pi + 2 * pi := fun u _ => by ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
                  ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
                ring
              linarith
            have hM_mul : M * pi + pi = 2 * M' * pi + L.card * pi := by
              have : M + 1 = 2 * M' + L.card := by dsimp only [M]; omega
              calc M * pi + pi = (M + 1) * pi := by ring
                _ = (2 * M' + L.card) * pi := by rw [this]
                _ = 2 * M' * pi + L.card * pi := by ring
            have hbig : 2 * M' * pi + 2 ≤ 2 * (∑ u ∈ L, k u + 1) * pi := by
              have h1 : M * pi ≤ p_rest + ∑ u ∈ L, p_u u := by rw [← hsplit]; exact hsum
              have h2 : p_rest + ∑ u ∈ L, t_u u + 1 ≤ M' * pi := by omega
              nlinarith
            nlinarith
          obtain ⟨D1, hm1, _, hsum1⟩ :=
            push_leaves_even hG h2p rG L par hpar_adj hpar_out k L (Finset.Subset.refl L) D hk_cond
          let F' : Unit × W' → ℕ := fun p => D1 (rG, p.2.val)
          have hF'_sum : M' * pebblingNumber (⊥ : SimpleGraph Unit) ≤ ∑ p : Unit × W', F' p := by
            rw [unit_pebblingNumber, mul_one]
            have heq : ∑ p : Unit × W', F' p = ∑ w ∈ R, D1 (rG, w) := by
              rw [Fintype.sum_prod_type_right]
              simp only [Fintype.sum_unique]
              exact (Finset.sum_subtype R (p := fun w => w ∉ L)
                (fun w => by simp [R]) (fun w => D1 (rG, w))).symm
            rw [heq]
            change (∑ w ∈ R, D (rG, w)) + ∑ u ∈ L, k u ≤ ∑ w ∈ R, D1 (rG, w) at hsum1
            omega
          obtain ⟨E', hm', h1'⟩ :=
            hIH Unit (⊥ : SimpleGraph Unit) unit_connected unit_hasTwoPebbling F' () hF'_sum
          have hm_lift := moves_lift_fiber (G := G) (H := H) S rG hm' D1 (fun _ => rfl)
          exact ⟨_, hm1.trans hm_lift, by simpa [hr_notL, S] using h1'⟩

end OMA.P_arxiv_1905_08683_R1_H1

theorem OMA.solution : OMA.R_arxiv_1905_08683_R1.H1 := by
  intro V W _ _ G H hG hH _ h2p
  apply OMA.P_arxiv_1905_08683_R1_H1.pebblingNumber_le_of_solvable
  intro D hsum ⟨rG, rH⟩
  obtain ⟨M, hM_pos, ⟨D0, hD0_sum, hD0_unsolv, _⟩, hupper⟩ :=
    OMA.P_arxiv_1905_08683_R1_H1.moews_tree_induction (Fintype.card W) W rfl H rH hH
  have hM_le : M ≤ OMA.S_arxiv_1905_08683.pebblingNumber H := by
    by_contra hlt
    push Not at hlt
    exact hD0_unsolv (OMA.P_arxiv_1905_08683_R1_H1.pebblingNumber_solvable_of_ge hH.connected
      (by omega) rH)
  have hge : M * OMA.S_arxiv_1905_08683.pebblingNumber G ≤ ∑ p : V × W, D p := by
    calc M * OMA.S_arxiv_1905_08683.pebblingNumber G
        ≤ OMA.S_arxiv_1905_08683.pebblingNumber H * OMA.S_arxiv_1905_08683.pebblingNumber G :=
          Nat.mul_le_mul_right _ hM_le
      _ = OMA.S_arxiv_1905_08683.pebblingNumber G * OMA.S_arxiv_1905_08683.pebblingNumber H :=
          Nat.mul_comm _ _
      _ = ∑ p : V × W, D p := hsum.symm
  exact hupper V G hG h2p D rG hge
