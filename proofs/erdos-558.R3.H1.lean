import OMAReductions.R_erdos_558_R3

/-!
# Proof of H1 for Erdos 558 R3

Proves the explicit four-cycle Ramsey bounds:
1. Upper bound `R k 2 2 ≤ k^2 + k + 2` for all `k` via monochromatic cherry counting
   and Cauchy-Schwarz.
2. Lower bound `p^2 < R k 2 2` for every prime `p ≤ k` via the symmetric `ZMod p`-coloring
   `((x₁, y₁), (x₂, y₂)) ↦ y₁ + y₂ - x₁ * x₂` on `ZMod p × ZMod p`.
-/

namespace Erdos558R3H1

open OMA.S_erdos_558 Finset

private lemma forces_mono {k s t m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : Forces k s t m₁) :
    Forces k s t m₂ := by
  intro c
  let emb : Fin m₁ ↪ Fin m₂ := Fin.castLEEmb hle
  let c' : Sym2 (Fin m₁) → Fin k := fun e => c (Sym2.map emb e)
  obtain ⟨i, S, T, hdisj, hS, hT, hcol⟩ := h c'
  refine ⟨i, S.map emb, T.map emb, ?_,
    by rw [card_map, hS], by rw [card_map, hT], ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_map.mp hx1 with ⟨a, ha, rfl⟩
    rcases mem_map.mp hx2 with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp hdisj ha (emb.injective hab ▸ hb)
  intro u hu v hv
  rcases mem_map.mp hu with ⟨u', hu', rfl⟩
  rcases mem_map.mp hv with ⟨v', hv', rfl⟩
  exact hcol u' hu' v' hv'

private lemma forces_zero_two_two : Forces 0 2 2 1 := by
  intro c
  exact Fin.elim0 (c s(0, 0))

private lemma forces_upper (k : ℕ) (hk : 1 ≤ k) : Forces k 2 2 (k ^ 2 + k + 2) := by
  set m := k ^ 2 + k + 2
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  intro c
  by_contra hno
  let deg (v : Fin m) (i : Fin k) : ℕ :=
    ((univ.erase v).filter (fun u => c s(v, u) = i)).card
  have hdeg_sum : ∀ v : Fin m, ∑ i : Fin k, deg v i = m - 1 := by
    intro v
    have hpart : ∑ i : Fin k, deg v i = (univ.erase v).card := by
      simpa [deg] using
        (Finset.card_eq_sum_card_fiberwise (s := univ.erase v) (t := (univ : Finset (Fin k)))
          (f := fun u => c s(v, u)) (fun _ _ => mem_univ _)).symm
    rw [hpart, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  let S : ℕ := ∑ v : Fin m, ∑ i : Fin k, deg v i * (deg v i - 1)
  have hS_lower : m * (m - 1) ^ 2 ≤ k * S + k * (m * (m - 1)) := by
    have hper : ∀ v : Fin m,
        (m - 1) ^ 2 ≤ k * ∑ i : Fin k, deg v i * (deg v i - 1) + k * (m - 1) := by
      intro v
      have hcs : (∑ i : Fin k, deg v i) ^ 2 ≤ k * ∑ i : Fin k, (deg v i) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k)))
          (f := fun i => (deg v i : ℤ))
        rw [card_univ, Fintype.card_fin] at h
        exact_mod_cast h
      rw [hdeg_sum v] at hcs
      have hsplit : ∑ i : Fin k, (deg v i) ^ 2 =
          ∑ i : Fin k, deg v i * (deg v i - 1) + ∑ i : Fin k, deg v i := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        cases hd : deg v i with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [hsplit, hdeg_sum v] at hcs
      linarith
    calc m * (m - 1) ^ 2
        = ∑ _v : Fin m, (m - 1) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin m, (k * ∑ i : Fin k, deg v i * (deg v i - 1) + k * (m - 1)) :=
          sum_le_sum fun v _ => hper v
      _ = k * S + k * (m * (m - 1)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hS_upper : S ≤ k * (m * (m - 1)) := by
    let cherries : Finset (Fin k × (Fin m × Fin m) × Fin m) :=
      (univ ×ˢ (univ : Finset (Fin m)).offDiag ×ˢ univ).filter fun t =>
        t.2.2 ≠ t.2.1.1 ∧ t.2.2 ≠ t.2.1.2 ∧
        c s(t.2.2, t.2.1.1) = t.1 ∧ c s(t.2.2, t.2.1.2) = t.1
    have hS_eq : S = cherries.card := by
      have h1 : ∀ v : Fin m, ∀ i : Fin k,
          deg v i * (deg v i - 1) =
            (((univ.erase v).filter (fun u => c s(v, u) = i)).offDiag).card := by
        intro v i
        rw [Finset.offDiag_card]
        change deg v i * (deg v i - 1) = deg v i * deg v i - deg v i
        rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : cherries.card =
          ∑ v : Fin m, ∑ i : Fin k,
            (((univ.erase v).filter (fun u => c s(v, u) = i)).offDiag).card := by
        have hbij : cherries.card =
            (∑ v : Fin m, ∑ i : Fin k,
              (cherries.filter (fun t => (t.2.2, t.1) = (v, i))).card) := by
          rw [← sum_product']
          exact Finset.card_eq_sum_card_fiberwise
            (s := cherries) (t := (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin k)))
            (f := fun t => (t.2.2, t.1)) (fun _ _ => mem_univ _)
        rw [hbij]
        refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
        refine Finset.card_bij (fun t _ => t.2.1) ?_ ?_ ?_
        · intro t ht
          simp only [cherries, mem_filter, mem_product, mem_univ, mem_offDiag, Prod.mk.injEq,
            true_and, and_true] at ht
          rcases ht with ⟨⟨huv, hv1, hv2, hc1, hc2⟩, rfl, rfl⟩
          simp only [mem_offDiag, mem_filter, mem_erase, mem_univ, and_true]
          exact ⟨⟨Ne.symm hv1, hc1⟩, ⟨Ne.symm hv2, hc2⟩, huv⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [cherries, mem_filter, mem_product, mem_univ, Prod.mk.injEq,
            true_and, and_true] at ht₁ ht₂
          rcases t₁ with ⟨i₁, p₁, v₁⟩
          rcases t₂ with ⟨i₂, p₂, v₂⟩
          dsimp only at heq ht₁ ht₂
          rcases ht₁ with ⟨_, rfl, rfl⟩
          rcases ht₂ with ⟨_, rfl, rfl⟩
          rw [heq]
        · intro p hp
          simp only [mem_offDiag, mem_filter, mem_erase, mem_univ, and_true] at hp
          rcases hp with ⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩, hne⟩
          refine ⟨(i, p, v), ?_, rfl⟩
          simp [cherries, hne, Ne.symm hp1, Ne.symm hp2, hc1, hc2]
      rw [h2]
      refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => h1 v i
    have hcard_le : cherries.card ≤ ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin m)).offDiag).card := by
      refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
      · intro t ht
        simp only [cherries, mem_coe, mem_filter, mem_product, mem_univ, true_and, and_true] at ht ⊢
        exact ht.1
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [cherries, mem_coe, mem_filter, mem_product, mem_univ, mem_offDiag, true_and, and_true] at ht₁ ht₂
        rcases t₁ with ⟨i₁, ⟨u₁, u₂⟩, v₁⟩
        rcases t₂ with ⟨i₂, ⟨w₁, w₂⟩, v₂⟩
        dsimp only at heq ht₁ ht₂
        rcases Prod.mk.inj heq with ⟨rfl, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        by_contra hne
        have hvne : v₁ ≠ v₂ := fun hv => hne (by rw [hv])
        apply hno
        refine ⟨i₁, {v₁, v₂}, {u₁, u₂}, ?_, card_pair hvne, card_pair ht₁.1, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
          · exact ht₁.2.1 rfl
          · exact ht₁.2.2.1 rfl
          · exact ht₂.2.1 rfl
          · exact ht₂.2.2.1 rfl
        · intro x hx y hy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact ht₁.2.2.2.1
          · exact ht₁.2.2.2.2
          · exact ht₂.2.2.2.1
          · exact ht₂.2.2.2.2
    rw [hS_eq]
    calc cherries.card
        ≤ ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin m)).offDiag).card := hcard_le
      _ = k * (m * m - m) := by
          rw [card_product, card_univ, Fintype.card_fin, Finset.offDiag_card, card_univ, Fintype.card_fin]
      _ = k * (m * (m - 1)) := by
          congr 1
          rw [Nat.mul_sub_left_distrib, mul_one]
  have hcomb : m * (m - 1) ^ 2 ≤ k * (k * (m * (m - 1))) + k * (m * (m - 1)) := by
    have : k * S ≤ k * (k * (m * (m - 1))) := Nat.mul_le_mul_left k hS_upper
    omega
  have hm1 : m - 1 = k ^ 2 + k + 1 := by omega
  rw [hm1] at hcomb
  nlinarith

private lemma not_forces_sq_prime {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    ¬ Forces k 2 2 (p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  let dec : Fin (p ^ 2) → ZMod p × ZMod p :=
    fun v => ((v.val / p : ℕ), (v.val % p : ℕ))
  have hdec_inj : Function.Injective dec := by
    intro u v huv
    rcases Prod.mk.inj huv with ⟨hq, hr⟩
    have huq : u.val / p < p := by
      have : u.val < p * p := by simpa [sq] using u.isLt
      exact Nat.div_lt_of_lt_mul this
    have hvq : v.val / p < p := by
      have : v.val < p * p := by simpa [sq] using v.isLt
      exact Nat.div_lt_of_lt_mul this
    have hur : u.val % p < p := Nat.mod_lt _ hp_pos
    have hvr : v.val % p < p := Nat.mod_lt _ hp_pos
    have hq' : u.val / p = v.val / p := by
      have := congrArg ZMod.val hq
      rwa [ZMod.val_natCast_of_lt huq, ZMod.val_natCast_of_lt hvq] at this
    have hr' : u.val % p = v.val % p := by
      have := congrArg ZMod.val hr
      rwa [ZMod.val_natCast_of_lt hur, ZMod.val_natCast_of_lt hvr] at this
    ext
    rw [← Nat.div_add_mod u.val p, ← Nat.div_add_mod v.val p, hq', hr']
  let colZ : Sym2 (Fin (p ^ 2)) → ZMod p :=
    Sym2.lift ⟨fun u v => (dec u).2 + (dec v).2 - (dec u).1 * (dec v).1,
      fun u v => by ring⟩
  let col : Sym2 (Fin (p ^ 2)) → Fin k :=
    fun e => ⟨(colZ e).val, lt_of_lt_of_le (ZMod.val_lt (colZ e)) hpk⟩
  intro hF
  obtain ⟨i, S, T, _hdisj, hS, hT, hcol⟩ := hF col
  rcases card_eq_two.mp hS with ⟨u₁, u₂, hu_ne, rfl⟩
  rcases card_eq_two.mp hT with ⟨v₁, v₂, hv_ne, rfl⟩
  have hcolZ : ∀ u ∈ ({u₁, u₂} : Finset (Fin (p ^ 2))), ∀ v ∈ ({v₁, v₂} : Finset (Fin (p ^ 2))),
      colZ s(u, v) = colZ s(u₁, v₁) := by
    intro u hu v hv
    have h1 : col s(u, v) = i := hcol u hu v hv
    have h2 : col s(u₁, v₁) = i := hcol u₁ (by simp) v₁ (by simp)
    have hval : (colZ s(u, v)).val = (colZ s(u₁, v₁)).val := by
      have := congrArg Fin.val (h1.trans h2.symm)
      simpa [col] using this
    exact ZMod.val_injective p hval
  have heq12 : colZ s(u₁, v₂) = colZ s(u₁, v₁) := hcolZ u₁ (by simp) v₂ (by simp)
  have heq21 : colZ s(u₂, v₁) = colZ s(u₁, v₁) := hcolZ u₂ (by simp) v₁ (by simp)
  have heq22 : colZ s(u₂, v₂) = colZ s(u₁, v₁) := hcolZ u₂ (by simp) v₂ (by simp)
  simp only [colZ, Sym2.lift_mk] at heq12 heq21 heq22
  set x₁ := (dec u₁).1
  set y₁ := (dec u₁).2
  set x₂ := (dec u₂).1
  set y₂ := (dec u₂).2
  set a₁ := (dec v₁).1
  set b₁ := (dec v₁).2
  set a₂ := (dec v₂).1
  set b₂ := (dec v₂).2
  have hsub1 : b₁ - b₂ = x₁ * (a₁ - a₂) := by linear_combination -heq12
  have hsub2 : b₁ - b₂ = x₂ * (a₁ - a₂) := by linear_combination heq21 - heq22
  have hmul0 : (x₁ - x₂) * (a₁ - a₂) = 0 := by linear_combination hsub2 - hsub1
  rcases mul_eq_zero.mp hmul0 with hx | ha
  · have hx_eq : x₁ = x₂ := sub_eq_zero.mp hx
    have hy_eq : y₁ = y₂ := by
      have : y₁ - y₂ = (x₁ - x₂) * a₁ := by linear_combination -heq21
      rw [hx_eq, sub_self, zero_mul] at this
      exact sub_eq_zero.mp this
    exact hu_ne (hdec_inj (Prod.ext hx_eq hy_eq))
  · have ha_eq : a₁ = a₂ := sub_eq_zero.mp ha
    have hb_eq : b₁ = b₂ := by
      rw [ha_eq, sub_self, mul_zero] at hsub1
      exact sub_eq_zero.mp hsub1
    exact hv_ne (hdec_inj (Prod.ext ha_eq hb_eq))

end Erdos558R3H1

open OMA.S_erdos_558 Erdos558R3H1

theorem OMA.solution : OMA.R_erdos_558_R3.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    refine ⟨?_, fun p hp hle => by have := hp.two_le; omega⟩
    have hle1 : R 0 2 2 ≤ 1 := Nat.sInf_le forces_zero_two_two
    omega
  · have hk1 : 1 ≤ k := by omega
    have hF : Forces k 2 2 (k ^ 2 + k + 2) := forces_upper k hk1
    refine ⟨Nat.sInf_le hF, fun p hp hpk => ?_⟩
    by_contra hle
    push Not at hle
    have hFR : Forces k 2 2 (R k 2 2) :=
      Nat.sInf_mem (s := {m : ℕ | Forces k 2 2 m}) ⟨k ^ 2 + k + 2, hF⟩
    exact not_forces_sq_prime hp hpk (forces_mono hle hFR)
