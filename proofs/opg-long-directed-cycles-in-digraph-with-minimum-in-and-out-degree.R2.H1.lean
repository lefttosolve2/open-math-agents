import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2
import Mathlib

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

namespace CamionProof

private lemma finRotate_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (finRotate k i).val = (i.val + 1) % k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [finRotate_apply, Fin.val_add_one]
  split_ifs with h
  · subst h
    simp
  · have hi : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun heq => h (Fin.ext heq)
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_iterate_val {k : ℕ} (hk : 0 < k) (i : Fin k) (n : ℕ) :
    ((finRotate k)^[n] i).val = (i.val + n) % k := by
  induction n with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', finRotate_val hk, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma exists_arc_across_cut {V : Type} {G : Digraph V} (hstrong : IsStrong G)
    (S : Set V) {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  suffices ∀ {z}, Relation.ReflTransGen G.Adj u z → z ∉ S → ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b from
    this (hstrong u w) hw
  intro z h
  induction h with
  | refl =>
    intro hu'
    exact absurd hu hu'
  | @tail y z _ hyz ih =>
    intro hz
    by_cases hy : y ∈ S
    · exact ⟨y, z, hy, hz, hyz⟩
    · exact ih hy

private lemma ne_of_adj {V : Type} {G : Digraph V} (hor : IsOriented G) {u v : V}
    (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact hor u u h h

private lemma exists_cycle_three {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hcard : 3 ≤ Fintype.card V) (hor : IsOriented G) (hstrong : IsStrong G)
    (htourn : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    HasDirectedCycleOfLength G 3 := by
  let u : V := Classical.arbitrary V
  obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) u
  obtain ⟨a, x₀, ha, _, hax₀⟩ :=
    exists_arc_across_cut hstrong {u} (Set.mem_singleton u) (by simpa using hvu)
  rw [Set.mem_singleton_iff] at ha
  subst ha
  let Out : Set V := {x | G.Adj u x}
  have hu_not_out : u ∉ Out := fun h => hor u u h h
  obtain ⟨x, y, hxOut, hyOut, hxy⟩ := exists_arc_across_cut hstrong Out hax₀ hu_not_out
  have hux : G.Adj u x := hxOut
  have hyu : y ≠ u := by
    rintro rfl
    exact hor u x hux hxy
  have hAdj_yu : G.Adj y u := by
    rcases htourn u y (Ne.symm hyu) with huy | hyu'
    · exact absurd huy hyOut
    · exact hyu'
  have hux_ne : u ≠ x := ne_of_adj hor hux
  have hxy_ne : x ≠ y := ne_of_adj hor hxy
  refine ⟨![u, x, y], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i
    fin_cases i
    · simpa using hux
    · simpa using hxy
    · simpa using hAdj_yu

private lemma extend_cycle {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (hk3 : 3 ≤ k) (hklt : k < Fintype.card V)
    (hor : IsOriented G) (hstrong : IsStrong G)
    (htourn : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hcyc : HasDirectedCycleOfLength G k) :
    HasDirectedCycleOfLength G (k + 1) := by
  classical
  obtain ⟨c, hc_inj, hc_adj⟩ := hcyc
  let C : Set V := Set.range c
  have hw₀_exists : ∃ w₀ : V, w₀ ∉ C := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.image c := by
      intro x _
      obtain ⟨i, rfl⟩ := h x
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_image_of_injective _ hc_inj, Finset.card_fin] at hle
    omega
  obtain ⟨w₀, hw₀C⟩ := hw₀_exists
  by_cases hmix : ∃ w, w ∉ C ∧ (∃ i, G.Adj (c i) w) ∧ (∃ j, G.Adj w (c j))
  · -- Case 1: some vertex outside C has both an in-arc from C and an out-arc to C.
    obtain ⟨w, hwC, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hmix
    have hpair : ∃ i : Fin k, G.Adj (c i) w ∧ G.Adj w (c (finRotate k i)) := by
      by_contra hno
      push Not at hno
      have hstep : ∀ n : ℕ, G.Adj (c ((finRotate k)^[n] i₀)) w := by
        intro n
        induction n with
        | zero => simpa using hi₀
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hnot_out := hno ((finRotate k)^[n] i₀) ih
          have hne : c (finRotate k ((finRotate k)^[n] i₀)) ≠ w := by
            intro heq
            exact hwC ⟨_, heq⟩
          rcases htourn _ _ hne with h1 | h2
          · exact h1
          · exact absurd h2 hnot_out
      have hreach : (finRotate k)^[k - i₀.val + j₀.val] i₀ = j₀ := by
        ext
        rw [finRotate_iterate_val (by omega)]
        have : i₀.val + (k - i₀.val + j₀.val) = j₀.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
      have hcontra := hstep (k - i₀.val + j₀.val)
      rw [hreach] at hcontra
      exact hor (c j₀) w hcontra hj₀
    obtain ⟨i, hi_in, hi_out⟩ := hpair
    let idx : Fin k → Fin k := fun r => ⟨(i.val + 1 + r.val) % k, Nat.mod_lt _ (by omega)⟩
    have hidx_inj : Function.Injective idx := by
      intro r₁ r₂ h
      have hval : (i.val + 1 + r₁.val) % k = (i.val + 1 + r₂.val) % k := congrArg Fin.val h
      have h1 : (i.val + 1 + r₁.val) % k =
          if i.val + 1 + r₁.val < k then i.val + 1 + r₁.val else i.val + 1 + r₁.val - k := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + 1 + r₂.val) % k =
          if i.val + 1 + r₂.val < k then i.val + 1 + r₂.val else i.val + 1 + r₂.val - k := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hval
      split_ifs at hval <;> exact Fin.ext (by omega)
    let c' : Fin k → V := fun r => c (idx r)
    have hc'_inj : Function.Injective c' := hc_inj.comp hidx_inj
    have hc'_zero : c' ⟨0, by omega⟩ = c (finRotate k i) := by
      dsimp only [c', idx]
      congr 1
      apply Fin.ext
      rw [finRotate_val (by omega)]
    have hc'_last : c' ⟨k - 1, by omega⟩ = c i := by
      dsimp only [c', idx]
      congr 1
      apply Fin.ext
      dsimp only
      have : i.val + 1 + (k - 1) = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    let d : Fin (k + 1) → V := fun r => if h : r.val < k then c' ⟨r.val, h⟩ else w
    refine ⟨d, ?_, ?_⟩
    · intro r₁ r₂ heq
      by_cases h₁ : r₁.val < k <;> by_cases h₂ : r₂.val < k
      · have hd1 : d r₁ = c' ⟨r₁.val, h₁⟩ := dif_pos h₁
        have hd2 : d r₂ = c' ⟨r₂.val, h₂⟩ := dif_pos h₂
        rw [hd1, hd2] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hc'_inj heq))
      · have hd1 : d r₁ = c' ⟨r₁.val, h₁⟩ := dif_pos h₁
        have hd2 : d r₂ = w := dif_neg h₂
        rw [hd1, hd2] at heq
        exact absurd ⟨idx ⟨r₁.val, h₁⟩, heq⟩ hwC
      · have hd1 : d r₁ = w := dif_neg h₁
        have hd2 : d r₂ = c' ⟨r₂.val, h₂⟩ := dif_pos h₂
        rw [hd1, hd2] at heq
        exact absurd ⟨idx ⟨r₂.val, h₂⟩, heq.symm⟩ hwC
      · exact Fin.ext (by omega)
    · intro r
      have hrot : (finRotate (k + 1) r).val = (r.val + 1) % (k + 1) :=
        finRotate_val (by omega) r
      by_cases h1 : r.val + 1 < k
      · have h2 : (finRotate (k + 1) r).val = r.val + 1 := by
          rw [hrot, Nat.mod_eq_of_lt (by omega)]
        have hr_lt : r.val < k := by omega
        have hrot_lt : (finRotate (k + 1) r).val < k := by omega
        have hd1 : d r = c' ⟨r.val, hr_lt⟩ := dif_pos hr_lt
        have hd2 : d (finRotate (k + 1) r) = c' ⟨r.val + 1, h1⟩ := by
          rw [show d (finRotate (k + 1) r) = c' ⟨(finRotate (k + 1) r).val, hrot_lt⟩
            from dif_pos hrot_lt]
          congr 1
          exact Fin.ext h2
        rw [hd1, hd2]
        have hstep_idx : finRotate k (idx ⟨r.val, hr_lt⟩) = idx ⟨r.val + 1, h1⟩ := by
          apply Fin.ext
          rw [finRotate_val (by omega)]
          dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [c', hstep_idx] using hc_adj (idx ⟨r.val, hr_lt⟩)
      · by_cases h2 : r.val + 1 = k
        · have hr_lt : r.val < k := by omega
          have hrot_val : (finRotate (k + 1) r).val = k := by
            rw [hrot, h2, Nat.mod_eq_of_lt (by omega)]
          have hd1 : d r = c i := by
            rw [show d r = c' ⟨r.val, hr_lt⟩ from dif_pos hr_lt]
            have : (⟨r.val, hr_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, hc'_last]
          have hd2 : d (finRotate (k + 1) r) = w := dif_neg (by omega)
          rw [hd1, hd2]
          exact hi_in
        · have hr_eq : r.val = k := by omega
          have hrot_val : (finRotate (k + 1) r).val = 0 := by
            rw [hrot, hr_eq, Nat.mod_self]
          have hd1 : d r = w := dif_neg (by omega)
          have hd2 : d (finRotate (k + 1) r) = c (finRotate k i) := by
            have hrot_lt : (finRotate (k + 1) r).val < k := by omega
            rw [show d (finRotate (k + 1) r) = c' ⟨(finRotate (k + 1) r).val, hrot_lt⟩
              from dif_pos hrot_lt]
            have : (⟨(finRotate (k + 1) r).val, hrot_lt⟩ : Fin k) = ⟨0, by omega⟩ :=
              Fin.ext hrot_val
            rw [this, hc'_zero]
          rw [hd1, hd2]
          exact hi_out
  · -- Case 2: every vertex outside C either dominates all of C or is dominated by all of C.
    let A : Set V := {w | w ∉ C ∧ ∀ i, G.Adj (c i) w}
    let B : Set V := {w | w ∉ C ∧ ∀ i, G.Adj w (c i)}
    have hAB : ∀ w, w ∉ C → w ∈ A ∨ w ∈ B := by
      intro w hwC
      have hne0 : c ⟨0, by omega⟩ ≠ w := fun h => hwC ⟨⟨0, by omega⟩, h⟩
      rcases htourn _ _ hne0 with h_in | h_out
      · left
        refine ⟨hwC, fun i => ?_⟩
        have hnei : c i ≠ w := fun h => hwC ⟨i, h⟩
        rcases htourn _ _ hnei with h1 | h2
        · exact h1
        · exact absurd ⟨w, hwC, ⟨⟨0, by omega⟩, h_in⟩, ⟨i, h2⟩⟩ hmix
      · right
        refine ⟨hwC, fun i => ?_⟩
        have hnei : c i ≠ w := fun h => hwC ⟨i, h⟩
        rcases htourn _ _ hnei with h1 | h2
        · exact absurd ⟨w, hwC, ⟨i, h1⟩, ⟨⟨0, by omega⟩, h_out⟩⟩ hmix
        · exact h2
    -- A is nonempty: cut from C to w₀ ∉ C.
    obtain ⟨u, a₀, huC, ha₀C, hua₀⟩ :=
      exists_arc_across_cut hstrong C ⟨⟨0, by omega⟩, rfl⟩ hw₀C
    obtain ⟨iu, rfl⟩ := huC
    have ha₀A : a₀ ∈ A := by
      rcases hAB a₀ ha₀C with hA | hB
      · exact hA
      · exact absurd (hB.2 iu) (hor (c iu) a₀ hua₀)
    -- Cut from A to c 0 ∉ A gives a ∈ A, b ∈ B with G.Adj a b.
    have hc0_notA : c ⟨0, by omega⟩ ∉ A := fun h => h.1 ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨a, b, haA, hbA, hab⟩ := exists_arc_across_cut hstrong A ha₀A hc0_notA
    have hbC : b ∉ C := by
      rintro ⟨i, rfl⟩
      exact hor (c i) a (haA.2 i) hab
    have hbB : b ∈ B := by
      rcases hAB b hbC with hA | hB
      · exact absurd hA hbA
      · exact hB
    have hab_ne : a ≠ b := ne_of_adj hor hab
    -- Replace c 1 with a -> b to obtain a (k + 1)-cycle.
    let d : Fin (k + 1) → V := fun r =>
      if r.val = 0 then c ⟨0, by omega⟩
      else if r.val = 1 then a
      else if r.val = 2 then b
      else c ⟨r.val - 1, by omega⟩
    have hd_0 : ∀ r : Fin (k + 1), r.val = 0 → d r = c ⟨0, by omega⟩ := fun r h => by
      dsimp only [d]; rw [if_pos h]
    have hd_1 : ∀ r : Fin (k + 1), r.val = 1 → d r = a := fun r h => by
      dsimp only [d]; rw [if_neg (by omega), if_pos h]
    have hd_2 : ∀ r : Fin (k + 1), r.val = 2 → d r = b := fun r h => by
      dsimp only [d]; rw [if_neg (by omega), if_neg (by omega), if_pos h]
    have hd_ge3 : ∀ r : Fin (k + 1), 3 ≤ r.val → d r = c ⟨r.val - 1, by omega⟩ := fun r h => by
      dsimp only [d]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hd_cases : ∀ r : Fin (k + 1),
        (r.val = 0 ∧ d r = c ⟨0, by omega⟩) ∨
        (r.val = 1 ∧ d r = a) ∨
        (r.val = 2 ∧ d r = b) ∨
        (3 ≤ r.val ∧ d r = c ⟨r.val - 1, by omega⟩) := by
      intro r
      by_cases h0 : r.val = 0
      · exact Or.inl ⟨h0, hd_0 r h0⟩
      · by_cases h1 : r.val = 1
        · exact Or.inr (Or.inl ⟨h1, hd_1 r h1⟩)
        · by_cases h2 : r.val = 2
          · exact Or.inr (Or.inr (Or.inl ⟨h2, hd_2 r h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, hd_ge3 r (by omega)⟩))
    refine ⟨d, ?_, ?_⟩
    · intro r₁ r₂ heq
      rcases hd_cases r₁ with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases hd_cases r₂ with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩
      all_goals rw [e1, e2] at heq
      · exact Fin.ext (by omega)
      · exact absurd ⟨_, heq⟩ haA.1
      · exact absurd ⟨_, heq⟩ hbC
      · have := congrArg Fin.val (hc_inj heq); exact Fin.ext (by dsimp at this; omega)
      · exact absurd ⟨_, heq.symm⟩ haA.1
      · exact Fin.ext (by omega)
      · exact absurd heq hab_ne
      · exact absurd ⟨_, heq.symm⟩ haA.1
      · exact absurd ⟨_, heq.symm⟩ hbC
      · exact absurd heq.symm hab_ne
      · exact Fin.ext (by omega)
      · exact absurd ⟨_, heq.symm⟩ hbC
      · have := congrArg Fin.val (hc_inj heq); exact Fin.ext (by dsimp at this; omega)
      · exact absurd ⟨_, heq⟩ haA.1
      · exact absurd ⟨_, heq⟩ hbC
      · have := congrArg Fin.val (hc_inj heq); exact Fin.ext (by dsimp at this; omega)
    · intro r
      have hrot : (finRotate (k + 1) r).val = (r.val + 1) % (k + 1) :=
        finRotate_val (by omega) r
      by_cases hr0 : r.val = 0
      · have hrv : (finRotate (k + 1) r).val = 1 := by
          rw [hrot, hr0, Nat.mod_eq_of_lt (by omega)]
        rw [hd_0 r hr0, hd_1 _ hrv]
        exact haA.2 ⟨0, by omega⟩
      · by_cases hr1 : r.val = 1
        · have hrv : (finRotate (k + 1) r).val = 2 := by
            rw [hrot, hr1, Nat.mod_eq_of_lt (by omega)]
          rw [hd_1 r hr1, hd_2 _ hrv]
          exact hab
        · by_cases hr2 : r.val = 2
          · have hrv : (finRotate (k + 1) r).val = 3 := by
              rw [hrot, hr2, Nat.mod_eq_of_lt (by omega)]
            rw [hd_2 r hr2, hd_ge3 _ (by omega)]
            have hidx2 : (⟨(finRotate (k + 1) r).val - 1, by omega⟩ : Fin k) = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx2]
            exact hbB.2 ⟨2, by omega⟩
          · by_cases hrk : r.val < k
            · have hrv : (finRotate (k + 1) r).val = r.val + 1 := by
                rw [hrot, Nat.mod_eq_of_lt (by omega)]
              rw [hd_ge3 r (by omega), hd_ge3 _ (by omega)]
              have hstep : finRotate k ⟨r.val - 1, by omega⟩ =
                  ⟨(finRotate (k + 1) r).val - 1, by omega⟩ := by
                apply Fin.ext
                rw [finRotate_val (by omega)]
                dsimp only
                have : r.val - 1 + 1 = r.val := by omega
                rw [this, Nat.mod_eq_of_lt hrk]
                omega
              simpa [hstep] using hc_adj ⟨r.val - 1, by omega⟩
            · have hr_eq : r.val = k := by omega
              have hrv : (finRotate (k + 1) r).val = 0 := by
                rw [hrot, hr_eq, Nat.mod_self]
              rw [hd_ge3 r (by omega), hd_0 _ hrv]
              have hstep : finRotate k ⟨r.val - 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext
                rw [finRotate_val (by omega)]
                dsimp only
                have : r.val - 1 + 1 = k := by omega
                rw [this, Nat.mod_self]
              simpa [hstep] using hc_adj ⟨r.val - 1, by omega⟩

end CamionProof

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H1 := by
  intro V _ _ G _ hcard hor hstrong htourn
  suffices ∀ m, 3 + m ≤ Fintype.card V → HasDirectedCycleOfLength G (3 + m) by
    have h := this (Fintype.card V - 3) (by omega)
    have heq : 3 + (Fintype.card V - 3) = Fintype.card V := by omega
    rwa [heq] at h
  intro m
  induction m with
  | zero =>
    intro _
    exact CamionProof.exists_cycle_three G hcard hor hstrong htourn
  | succ m ih =>
    intro hm
    exact CamionProof.extend_cycle G (3 + m) (by omega) (by omega) hor hstrong htourn (ih (by omega))
