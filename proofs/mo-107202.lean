import OMAStatements.S_mo_107202
import Mathlib

namespace OMA.X_mo_107202
open OMA.S_mo_107202 SimpleGraph Classical

def forced (m : ℕ) {n : ℕ} (i j : Fin n) : Prop :=
  (i.val = 0 ∧ m ≤ j.val) ∨ (j.val = 0 ∧ m ≤ i.val)

def free (m : ℕ) {n : ℕ} (i j : Fin n) : Prop :=
  ¬(m ≤ i.val ∧ m ≤ j.val) ∧ ¬ forced m i j

lemma forced_symm {m n : ℕ} {i j : Fin n} (h : forced m i j) : forced m j i := by
  unfold forced at *; tauto

lemma free_symm {m n : ℕ} {i j : Fin n} (h : free m i j) : free m j i := by
  unfold free forced at *; tauto

def K0 (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (forced m i j ∨ (free m i j ∧ G.Adj i j))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl (forced_symm h))
    (fun h => Or.inr ⟨free_symm h.1, h.2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def K1 (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (forced m i j ∨ (free m i j ∧ ¬ G.Adj i j))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl (forced_symm h))
    (fun h => Or.inr ⟨free_symm h.1, fun h' => h.2 (h'.symm)⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma K0_adj {m n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (K0 m G).Adj i j ↔ i ≠ j ∧ (forced m i j ∨ (free m i j ∧ G.Adj i j)) := Iff.rfl

lemma K1_adj' {m n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (K1 m G).Adj i j ↔ i ≠ j ∧ (forced m i j ∨ (free m i j ∧ ¬ G.Adj i j)) := Iff.rfl

noncomputable def Psi (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  if (K0 m G).Connected then K0 m G else K1 m G

lemma Psi_noSS {m n : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n)) {i j : Fin n}
    (h : (Psi m G).Adj i j) (hi : m ≤ i.val) : j.val < m := by
  by_contra hj
  push Not at hj
  unfold Psi at h
  split_ifs at h
  · rcases ((K0_adj _ _ _).1 h).2 with h2 | h2
    · unfold forced at h2; omega
    · exact h2.1.1 ⟨hi, hj⟩
  · rcases ((K1_adj' _ _ _).1 h).2 with h2 | h2
    · unfold forced at h2; omega
    · exact h2.1.1 ⟨hi, hj⟩

lemma nr_facts {m n : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n)) (o : Fin n) (ho : o.val = 0)
    (w : Fin n) (hw : ¬ (K0 m G).Reachable o w) : w.val ≠ 0 ∧ w.val < m := by
  constructor
  · intro h
    apply hw
    rw [show w = o from Fin.ext (by omega)]
  · by_contra h
    push Not at h
    apply hw
    apply Adj.reachable
    refine (K0_adj _ _ _).2 ⟨?_, Or.inl (Or.inl ⟨ho, h⟩)⟩
    intro e
    rw [← e] at h
    omega

lemma K1_adj {m n : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n)) (o : Fin n) (ho : o.val = 0)
    (w : Fin n) (hw : ¬ (K0 m G).Reachable o w) (v : Fin n) (hv : (K0 m G).Reachable o v) :
    (K1 m G).Adj w v := by
  obtain ⟨hw0, hwm⟩ := nr_facts hm G o ho w hw
  have hne : w ≠ v := by rintro rfl; exact hw hv
  have hfree : free m w v := ⟨by omega, by unfold forced; omega⟩
  refine (K1_adj' _ _ _).2 ⟨hne, Or.inr ⟨hfree, fun hG => hw (hv.trans (Adj.reachable ?_))⟩⟩
  exact (K0_adj _ _ _).2 ⟨hne.symm, Or.inr ⟨free_symm hfree, hG.symm⟩⟩

lemma Psi_conn {m n : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n)) (o : Fin n) (ho : o.val = 0) :
    (Psi m G).Connected := by
  unfold Psi
  split_ifs with h
  · exact h
  · have : ∃ y, ¬ (K0 m G).Reachable o y := by
      by_contra hc
      push Not at hc
      exact h ((connected_iff_exists_forall_reachable _).2 ⟨o, hc⟩)
    obtain ⟨y, hy⟩ := this
    rw [connected_iff_exists_forall_reachable]
    refine ⟨y, fun w => ?_⟩
    by_cases hw : (K0 m G).Reachable o w
    · exact (K1_adj hm G o ho y hy w hw).reachable
    · have h1 := K1_adj hm G o ho y hy o (Reachable.refl o)
      have h2 := K1_adj hm G o ho w hw o (Reachable.refl o)
      exact h1.reachable.trans h2.symm.reachable

def f (m : ℕ) {s : ℕ} (k : Fin (s + 1)) : ℕ := if k.val = 0 then 0 else m + k.val - 1

noncomputable def code (m : ℕ) {s : ℕ} (G : SimpleGraph (Fin (m + s))) :
    (Fin (s + 1) → Fin (s + 1) → Bool) × Bool :=
  (fun k l => decide (∃ i j : Fin (m + s), i.val = f m k ∧ j.val = f m l ∧ G.Adj i j),
    decide (K0 m G).Connected)

lemma exists_k {m s : ℕ} (hm : 1 ≤ m) (i : Fin (m + s)) (hi : i.val = 0 ∨ m ≤ i.val) :
    ∃ k : Fin (s + 1), f m k = i.val := by
  rcases hi with h | h
  · exact ⟨0, by simp [f, h]⟩
  · refine ⟨⟨i.val - m + 1, by omega⟩, ?_⟩
    show (if i.val - m + 1 = 0 then 0 else m + (i.val - m + 1) - 1) = i.val
    rw [if_neg (by omega)]
    omega

lemma fiber_inj {m s : ℕ} (hm : 1 ≤ m) {G G' : SimpleGraph (Fin (m + s))}
    (hP : Psi m G = Psi m G') (hc : code m G = code m G') : G = G' := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  by_cases hf : free m i j
  · have hfc : ¬ forced m i j := hf.2
    have hb := congrArg Prod.snd hc
    simp only [code, decide_eq_decide] at hb
    by_cases h0 : (K0 m G).Connected
    · have h0' : (K0 m G').Connected := hb.1 h0
      have e1 : Psi m G = K0 m G := if_pos h0
      have e2 : Psi m G' = K0 m G' := if_pos h0'
      have e := congrArg (fun H : SimpleGraph (Fin (m + s)) => H.Adj i j) (e1.symm.trans (hP.trans e2))
      simp only [eq_iff_iff, K0_adj] at e
      constructor
      · intro hG
        have := e.1 ⟨hij, Or.inr ⟨hf, hG⟩⟩
        rcases this.2 with h | h
        · exact absurd h hfc
        · exact h.2
      · intro hG
        have := e.2 ⟨hij, Or.inr ⟨hf, hG⟩⟩
        rcases this.2 with h | h
        · exact absurd h hfc
        · exact h.2
    · have h0' : ¬ (K0 m G').Connected := fun h => h0 (hb.2 h)
      have e1 : Psi m G = K1 m G := if_neg h0
      have e2 : Psi m G' = K1 m G' := if_neg h0'
      have e := congrArg (fun H : SimpleGraph (Fin (m + s)) => H.Adj i j) (e1.symm.trans (hP.trans e2))
      simp only [eq_iff_iff, K1_adj'] at e
      constructor
      · intro hG
        by_contra hG'
        have := e.2 ⟨hij, Or.inr ⟨hf, hG'⟩⟩
        rcases this.2 with h | h
        · exact absurd h hfc
        · exact h.2 hG
      · intro hG
        by_contra hG'
        have := e.1 ⟨hij, Or.inr ⟨hf, hG'⟩⟩
        rcases this.2 with h | h
        · exact absurd h hfc
        · exact h.2 hG
  · have hsp : (i.val = 0 ∨ m ≤ i.val) ∧ (j.val = 0 ∨ m ≤ j.val) := by
      unfold free forced at hf
      by_contra hcon
      apply hf
      constructor <;> omega
    obtain ⟨k, hk⟩ := exists_k hm i hsp.1
    obtain ⟨l, hl⟩ := exists_k hm j hsp.2
    have hd := congrFun (congrFun (congrArg Prod.fst hc) k) l
    simp only [code, decide_eq_decide] at hd
    have key : ∀ H : SimpleGraph (Fin (m + s)),
        (∃ i' j' : Fin (m + s), i'.val = f m k ∧ j'.val = f m l ∧ H.Adj i' j') ↔ H.Adj i j := by
      intro H
      constructor
      · rintro ⟨i', j', h1, h2, h3⟩
        rw [show i' = i from Fin.ext (by omega), show j' = j from Fin.ext (by omega)] at h3
        exact h3
      · intro h
        exact ⟨i, j, hk.symm, hl.symm, h⟩
    rw [← key G, ← key G']
    exact hd

lemma weight_mono {n : ℕ} (p : Fin n → Plane) {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    weight p G ≤ weight p H := by
  unfold weight
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h h1.2⟩ h2
  · exact dist_nonneg
  · exact le_rfl

noncomputable def xc (m : ℕ) (L : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  if i.val < m then (i.val : ℝ) else L + i.val

noncomputable def pt (m : ℕ) (L : ℝ) {n : ℕ} (i : Fin n) : Plane :=
  EuclideanSpace.single (0 : Fin 2) (xc m L i)

lemma dist_pt {m n : ℕ} {L : ℝ} (i j : Fin n) : dist (pt m L i) (pt m L j) = |xc m L i - xc m L j| := by
  simp [pt, Real.dist_eq]

lemma weight_T {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) {L : ℝ} (hL : 0 ≤ L)
    (G T : SimpleGraph (Fin (m + s))) (hT : T.IsTree) (hle : T ≤ Psi m G) :
    (s : ℝ) * L ≤ weight (pt m L) T := by
  have : Nontrivial (Fin (m + s)) := Fin.nontrivial_iff_two_le.2 (by omega)
  unfold weight
  rw [Finset.sum_comm]
  let e : Fin s ↪ Fin (m + s) := ⟨fun k => ⟨m + k.val, by omega⟩, by
    intro k k' h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩
  have he : ∀ k, (e k).val = m + k.val := fun k => rfl
  have hnn : ∀ j : Fin (m + s), 0 ≤ ∑ i : Fin (m + s),
      (if i < j ∧ T.Adj i j then dist (pt m L i) (pt m L j) else 0) := by
    intro j
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  calc (s : ℝ) * L = ∑ _k : Fin s, L := by simp
    _ ≤ ∑ k : Fin s, ∑ i : Fin (m + s),
          (if i < e k ∧ T.Adj i (e k) then dist (pt m L i) (pt m L (e k)) else 0) := by
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨y, hy⟩ := hT.1.preconnected.exists_adj_of_nontrivial (e k)
        have hyS : y.val < m := Psi_noSS hm G (hle hy) (by rw [he]; omega)
        have hlt : y < e k := by
          rw [Fin.lt_def, he]; omega
        calc L ≤ dist (pt m L y) (pt m L (e k)) := by
              rw [dist_pt]
              have h1 : xc m L y = y.val := by simp [xc, hyS]
              have h2 : xc m L (e k) = L + (m + k.val : ℕ) := by
                unfold xc
                rw [if_neg (by rw [he]; omega), he]
              rw [h1, h2, abs_sub_comm, abs_of_nonneg]
              · have : (y.val : ℝ) ≤ ((m + k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : y.val ≤ m + k.val)
                linarith
              · have : (y.val : ℝ) ≤ ((m + k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : y.val ≤ m + k.val)
                linarith
          _ = (if y < e k ∧ T.Adj y (e k) then dist (pt m L y) (pt m L (e k)) else 0) := by
              rw [if_pos ⟨hlt, hy.symm⟩]
          _ ≤ _ := Finset.single_le_sum (f := fun i => if i < e k ∧ T.Adj i (e k) then
                dist (pt m L i) (pt m L (e k)) else 0)
                (fun i _ => by split_ifs <;> first | exact dist_nonneg | exact le_rfl)
                (Finset.mem_univ y)
    _ = ∑ j ∈ Finset.univ.map e, ∑ i : Fin (m + s),
          (if i < j ∧ T.Adj i j then dist (pt m L i) (pt m L j) else 0) := by
        rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)

def Hg (m : ℕ) {n : ℕ} : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val < m ↔ j.val < m) ∨ (i.val = 0 ∧ j.val = m) ∨ (j.val = 0 ∧ i.val = m))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma Hg_adj {m n : ℕ} (i j : Fin n) : (Hg m).Adj i j ↔
    i ≠ j ∧ ((i.val < m ↔ j.val < m) ∨ (i.val = 0 ∧ j.val = m) ∨ (j.val = 0 ∧ i.val = m)) := Iff.rfl

lemma Hg_conn {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) : (Hg m : SimpleGraph (Fin (m + s))).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let o : Fin (m + s) := ⟨0, by omega⟩
  let x0 : Fin (m + s) := ⟨m, by omega⟩
  have hox : (Hg m).Adj o x0 := (Hg_adj _ _).2 ⟨by simp [o, x0, Fin.ext_iff]; omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  refine ⟨o, fun v => ?_⟩
  by_cases hv : v.val < m
  · by_cases hv0 : v = o
    · rw [hv0]
    · exact Adj.reachable ((Hg_adj _ _).2 ⟨Ne.symm hv0, Or.inl (by simp [o]; omega)⟩)
  · by_cases hvx : v = x0
    · rw [hvx]; exact hox.reachable
    · exact hox.reachable.trans (Adj.reachable ((Hg_adj _ _).2 ⟨Ne.symm hvx, Or.inl (by simp [x0]; omega)⟩))

lemma weight_H {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) {L : ℝ} (hL : ((m + s : ℕ) : ℝ) < L) :
    weight (pt m L) (Hg m : SimpleGraph (Fin (m + s))) ≤ ((m + s : ℕ) : ℝ) ^ 3 + L := by
  set N : ℝ := ((m + s : ℕ) : ℝ) with hN
  have hN0 : (0 : ℝ) ≤ N := by rw [hN]; positivity
  let o : Fin (m + s) := ⟨0, by omega⟩
  let x0 : Fin (m + s) := ⟨m, by omega⟩
  unfold weight
  have hb : ∀ i j : Fin (m + s), (if i < j ∧ (Hg m).Adj i j then dist (pt m L i) (pt m L j) else 0)
      ≤ N + (if i = o then (if j = x0 then L else 0) else 0) := by
    intro i j
    have hi : (i.val : ℝ) < N := by rw [hN]; exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < N := by rw [hN]; exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hL0 : 0 ≤ L := by linarith
    split_ifs with h1 h2 h3
    · -- bridge
      rw [dist_pt]
      have ei : i.val = 0 := by rw [h2]
      have ej : j.val = m := by rw [h3]
      have h1' : xc m L i = 0 := by simp [xc, ei]; omega
      have h2' : xc m L j = L + m := by simp [xc, ej]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rw [h1', h2', abs_sub_comm, abs_of_nonneg (by linarith)]
      have : (m : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
      linarith
    · rw [dist_pt, add_zero]
      have hadj := ((Hg_adj _ _).1 h1.2).2
      have hcase : (i.val < m ↔ j.val < m) := by
        rcases hadj with h | h | h
        · exact h
        · exact absurd (Fin.ext (by simp [x0]; omega)) h3
        · have := Fin.lt_def.1 h1.1; omega
      rw [abs_le]
      by_cases him : i.val < m
      · have hjm : j.val < m := hcase.1 him
        simp only [xc, him, hjm, if_true]
        constructor <;> linarith
      · have hjm : ¬ j.val < m := fun h => him (hcase.2 h)
        simp only [xc, him, hjm, if_false]
        constructor <;> linarith
    · rw [dist_pt, add_zero]
      have hadj := ((Hg_adj _ _).1 h1.2).2
      have hcase : (i.val < m ↔ j.val < m) := by
        rcases hadj with h | h | h
        · exact h
        · exact absurd (Fin.ext (by simp [o]; omega)) h2
        · have := Fin.lt_def.1 h1.1; omega
      rw [abs_le]
      by_cases him : i.val < m
      · have hjm : j.val < m := hcase.1 him
        simp only [xc, him, hjm, if_true]
        constructor <;> linarith
      · have hjm : ¬ j.val < m := fun h => him (hcase.2 h)
        simp only [xc, him, hjm, if_false]
        constructor <;> linarith
    all_goals linarith
  calc _ ≤ ∑ i : Fin (m + s), ∑ j : Fin (m + s), (N + (if i = o then (if j = x0 then L else 0) else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
    _ = N ^ 3 + L := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp [Finset.sum_ite_eq', hN]
        ring

lemma pt_inj {m n : ℕ} {L : ℝ} (hL : (n : ℝ) < L) : Function.Injective (pt m L : Fin n → Plane) := by
  intro i j h
  have h0 := congrArg (fun v : Plane => v 0) h
  simp only [pt] at h0
  simp at h0
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold xc at h0
  apply Fin.ext
  split_ifs at h0
  · exact_mod_cast h0
  · linarith
  · linarith
  · have : (i.val : ℝ) = j.val := by linarith
    exact_mod_cast this

end OMA.X_mo_107202

open OMA.X_mo_107202 OMA.S_mo_107202 SimpleGraph Classical in
theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  refine ⟨Fintype.card ((Fin (⌈a⌉₊ + 1 + 1) → Fin (⌈a⌉₊ + 1 + 1) → Bool) × Bool), ⌈a⌉₊ + 1 + 1,
    Fintype.card_pos, ?_⟩
  intro n hn
  set s := ⌈a⌉₊ + 1 with hsdef
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by omega⟩
  have hm : 1 ≤ m := by omega
  have hs : 1 ≤ s := by omega
  set N : ℝ := ((m + s : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set L : ℝ := a * N ^ 3 + N + 1 with hLdef
  have hLN : N < L := by have : 0 ≤ a * N ^ 3 := by positivity
                         linarith
  have hsa : a + 1 ≤ (s : ℝ) := by
    rw [hsdef]; push_cast; linarith [Nat.le_ceil a]
  obtain ⟨B, hBle, hB⟩ := (Hg_conn hm hs).exists_isTree_le
  have hwB : weight (pt m L) B ≤ N ^ 3 + L :=
    (weight_mono _ hBle).trans (weight_H hm hs hLN)
  have hexp : ∀ G : SimpleGraph (Fin (m + s)), expensive a (pt m L) (Psi m G) := by
    intro G
    refine ⟨Psi_conn hm G ⟨0, by omega⟩ rfl, B, hB, fun T hTle hT => ?_⟩
    have h1 := weight_T hm hs (L := L) (le_of_lt (lt_of_le_of_lt hN0 hLN)) G T hT hTle
    have h2 : a * weight (pt m L) B ≤ a * (N ^ 3 + L) := mul_le_mul_of_nonneg_left hwB ha.le
    have h3 : (a + 1) * L ≤ (s : ℝ) * L := mul_le_mul_of_nonneg_right hsa (by linarith)
    have h4 : a * N ^ 3 < L := by rw [hLdef]; linarith
    linarith
  refine ⟨pt m L, pt_inj (by simpa [hN] using hLN), fun i => by simp [pt], ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hfib : ∀ H ∈ (Finset.univ : Finset (SimpleGraph (Fin (m + s)))).image (Psi m),
      (Finset.univ.filter (fun G => Psi m G = H)).card ≤
        Fintype.card ((Fin (s + 1) → Fin (s + 1) → Bool) × Bool) := by
    intro H _
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (code m)
    · intro G _; exact Finset.mem_univ _
    · intro G hG G' hG' hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hG hG'
      exact fiber_inj hm (hG.trans hG'.symm) hc
  calc _ ≤ _ := Finset.card_le_mul_card_image _ _ hfib
    _ ≤ Fintype.card ((Fin (s + 1) → Fin (s + 1) → Bool) × Bool) *
          Fintype.card {G : SimpleGraph (Fin (m + s)) // expensive a (pt m L) G} := by
        gcongr
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro H hH
        obtain ⟨G, _, rfl⟩ := Finset.mem_image.1 hH
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hexp G⟩
