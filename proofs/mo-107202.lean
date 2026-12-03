import OMAStatements.S_mo_107202
import Mathlib

open SimpleGraph

theorem mg107_path_tree (k : ℕ) : (pathGraph (k+1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected k, ?_⟩
  have e : Fin k ≃ (pathGraph (k+1)).edgeSet := Equiv.ofBijective
    (fun i => ⟨s(i.castSucc, i.succ), by simp [pathGraph_adj]⟩) (by
      constructor
      · intro a b h
        simp only [Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ] at h
        apply Fin.ext; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
        rw [mem_edgeSet, pathGraph_adj] at he
        rcases he with h | h
        · refine ⟨⟨u.val, by have := v.isLt; omega⟩, ?_⟩
          apply Subtype.ext
          simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          first | exact Or.inl ⟨trivial, h⟩ | exact Or.inr ⟨trivial, h⟩ | simp [h]
        · refine ⟨⟨v.val, by have := u.isLt; omega⟩, ?_⟩
          apply Subtype.ext
          simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          first | exact Or.inl ⟨trivial, h⟩ | exact Or.inr ⟨trivial, h⟩ | simp [h])
  rw [← Nat.card_congr e]; simp

def mg107_r (m : ℕ) {n : ℕ} (bs : Fin n) (H : SimpleGraph (Fin n)) (c : Prop) (i j : Fin n) :
    Prop :=
  (i.val < m ∧ j = bs) ∨ (m ≤ i.val ∧ m ≤ j.val ∧ (H.Adj i j ↔ c)) ∨
    (i.val < m ∧ m ≤ j.val ∧ j ≠ bs ∧ H.Adj i j)

def mg107_Phi (m : ℕ) {n : ℕ} (bs : Fin n) (H : SimpleGraph (Fin n)) (c : Prop) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (mg107_r m bs H c)

theorem mg107_noAA (m : ℕ) {n : ℕ} (bs : Fin n) (hbs : bs.val = m) (H : SimpleGraph (Fin n))
    (c : Prop) (i j : Fin n) (h : (mg107_Phi m bs H c).Adj i j) : ¬ (i.val < m ∧ j.val < m) := by
  rintro ⟨hi, hj⟩
  rw [mg107_Phi, fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  unfold mg107_r at h
  rcases h with (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩) <;> omega

theorem mg107_star (m : ℕ) {n : ℕ} (bs : Fin n) (hbs : bs.val = m) (H : SimpleGraph (Fin n))
    (c : Prop) (i : Fin n) (hi : i.val < m) : (mg107_Phi m bs H c).Adj i bs := by
  rw [mg107_Phi, fromRel_adj]
  refine ⟨fun h => by rw [h] at hi; omega, Or.inl (Or.inl ⟨hi, rfl⟩)⟩

theorem mg107_BB (m : ℕ) {n : ℕ} (bs : Fin n) (H : SimpleGraph (Fin n))
    (c : Prop) (i j : Fin n) (hi : m ≤ i.val) (hj : m ≤ j.val) (hne : i ≠ j) :
    (mg107_Phi m bs H c).Adj i j ↔ (H.Adj i j ↔ c) := by
  rw [mg107_Phi, fromRel_adj]
  unfold mg107_r
  have h1 : ¬ i.val < m := by omega
  have h2 : ¬ j.val < m := by omega
  simp only [h1, h2, false_and, false_or, or_false, hi, hj, true_and, ne_eq, hne,
    not_false_eq_true, H.adj_comm j i, or_self]

theorem mg107_AB (m : ℕ) {n : ℕ} (bs : Fin n) (H : SimpleGraph (Fin n))
    (c : Prop) (i j : Fin n) (hi : i.val < m) (hj : m ≤ j.val) (hjb : j ≠ bs) :
    (mg107_Phi m bs H c).Adj i j ↔ H.Adj i j := by
  rw [mg107_Phi, fromRel_adj]
  unfold mg107_r
  have h2 : ¬ j.val < m := by omega
  have h1 : ¬ m ≤ i.val := by omega
  have hne : i ≠ j := by intro h; rw [h] at hi; omega
  simp only [h1, h2, hjb, hi, hj, hne, false_and, and_false, false_or, or_false, true_and,
    ne_eq, not_false_eq_true]

theorem mg107_conn (m : ℕ) {n : ℕ} (bs : Fin n) (hbs : bs.val = m) (H : SimpleGraph (Fin n)) :
    (mg107_Phi m bs H (H.induce {i : Fin n | m ≤ i.val}).Connected).Connected := by
  set c := (H.induce {i : Fin n | m ≤ i.val}).Connected with hcdef
  have hreach : ∀ v : Fin n, (mg107_Phi m bs H c).Reachable v bs := by
    intro v
    by_cases hv : v.val < m
    · exact (mg107_star m bs hbs H c v hv).reachable
    · let u : {i : Fin n | m ≤ i.val} := ⟨v, by simp only [Set.mem_setOf_eq]; omega⟩
      let w : {i : Fin n | m ≤ i.val} := ⟨bs, by simp only [Set.mem_setOf_eq]; omega⟩
      by_cases hc : c
      · let hom : (H.induce {i : Fin n | m ≤ i.val}) →g (mg107_Phi m bs H c) :=
          ⟨fun x => x.val, fun {x y} hxy => by
            have hne : x.val ≠ y.val := fun h => (H.induce _).ne_of_adj hxy (Subtype.ext h)
            rw [comap_adj] at hxy
            exact (mg107_BB m bs H c x.val y.val x.2 y.2 hne).mpr (iff_of_true hxy hc)⟩
        exact (hc.preconnected u w).map hom
      · have hpc := (connected_or_preconnected_compl (G := H.induce {i : Fin n | m ≤ i.val})).resolve_left hc
        let hom : (H.induce {i : Fin n | m ≤ i.val})ᶜ →g (mg107_Phi m bs H c) :=
          ⟨fun x => x.val, fun {x y} hxy => by
            rw [compl_adj, comap_adj] at hxy
            have hne : x.val ≠ y.val := fun h => hxy.1 (Subtype.ext h)
            exact (mg107_BB m bs H c x.val y.val x.2 y.2 hne).mpr (iff_of_false hxy.2 hc)⟩
        exact (hpc u w).map hom
  rw [connected_iff]
  exact ⟨fun u v => (hreach u).trans (hreach v).symm, ⟨bs⟩⟩

open OMA.S_mo_107202 in
theorem mg107_w {n : ℕ} (p : Fin n → Plane) (G : SimpleGraph (Fin n)) :
    weight p G = ∑ i : Fin n, ∑ j : Fin n,
      @ite _ (i < j ∧ G.Adj i j) (Classical.propDecidable _) (dist (p i) (p j)) 0 := by
  unfold weight
  congr 1; ext i; congr 1; ext j
  congr 1

open OMA.S_mo_107202 in
theorem mg107_lower (D : ℝ) (m n : ℕ) (hmn : m < n) (bs : Fin n) (hbs : bs.val = m)
    (x : Fin n → ℝ) (p : Fin n → Plane) (hd : ∀ i j, dist (p i) (p j) = |x i - x j|)
    (hgap : ∀ i j : Fin n, i.val < m → m ≤ j.val → D + 1 ≤ x j - x i)
    (G T : SimpleGraph (Fin n)) (hnoAA : ∀ i j, G.Adj i j → ¬(i.val < m ∧ j.val < m))
    (hTG : T ≤ G) (hT : T.IsTree) : m * (D + 1) ≤ weight p T := by
  have hnb : ∀ i : Fin n, i.val < m → ∃ j, T.Adj i j := by
    intro i hi
    have hne : i ≠ bs := by intro h; rw [h] at hi; omega
    obtain ⟨w⟩ := hT.1.preconnected i bs
    cases w with
    | nil => exact absurd rfl hne
    | cons h _ => exact ⟨_, h⟩
  choose f hf using hnb
  rw [mg107_w]
  set F : Fin n → ℝ := fun i => ∑ j : Fin n,
      @ite _ (i < j ∧ T.Adj i j) (Classical.propDecidable _) (dist (p i) (p j)) 0 with hF
  have hterm : ∀ i : Fin n, 0 ≤ F i := fun i =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hk : ∀ k : Fin m, D + 1 ≤ F (Fin.castLEEmb hmn.le k) := by
    intro k
    set i : Fin n := Fin.castLEEmb hmn.le k
    have hi : i.val < m := k.isLt
    have hj := hf i hi
    have hjB : m ≤ (f i hi).val := by
      by_contra h; exact hnoAA _ _ (hTG hj) ⟨hi, by omega⟩
    have hlt : i < f i hi := Fin.lt_def.mpr (by omega)
    calc D + 1 ≤ x (f i hi) - x i := hgap _ _ hi hjB
      _ ≤ dist (p i) (p (f i hi)) := by rw [hd, abs_sub_comm]; exact le_abs_self _
      _ = @ite _ (i < f i hi ∧ T.Adj i (f i hi)) (Classical.propDecidable _)
            (dist (p i) (p (f i hi))) 0 := by rw [if_pos ⟨hlt, hj⟩]
      _ ≤ F i := Finset.single_le_sum (f := fun j => @ite _ (i < j ∧ T.Adj i j)
            (Classical.propDecidable _) (dist (p i) (p j)) 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ _)
  calc (m : ℝ) * (D + 1) = ∑ k : Fin m, (D + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin m, F (Fin.castLEEmb hmn.le k) := Finset.sum_le_sum (fun k _ => hk k)
    _ = ∑ i ∈ Finset.univ.map (Fin.castLEEmb hmn.le), F i := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ i, F i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hterm i)

open OMA.S_mo_107202 in
theorem mg107_upper (D : ℝ) (hD : 0 ≤ D) (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (x : Fin n → ℝ) (p : Fin n → Plane) (hd : ∀ i j, dist (p i) (p j) = |x i - x j|)
    (hstep : ∀ i j : Fin n, j.val = i.val + 1 → |x i - x j| ≤ 1 + if i.val + 1 = m then D else 0) :
    weight p (pathGraph n) ≤ n + D := by
  rw [mg107_w]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, @ite _ (i < j ∧ (pathGraph n).Adj i j)
      (Classical.propDecidable _) (dist (p i) (p j)) 0) ≤ 1 + if i.val + 1 = m then D else 0 := by
    intro i
    have hK : (0 : ℝ) ≤ 1 + if i.val + 1 = m then D else 0 := by split_ifs <;> linarith
    by_cases hi : i.val + 1 < n
    · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin n)]
      · by_cases hc : i < (⟨i.val + 1, hi⟩ : Fin n) ∧ (pathGraph n).Adj i ⟨i.val + 1, hi⟩
        · rw [if_pos hc, hd]; exact hstep i ⟨i.val + 1, hi⟩ rfl
        · rw [if_neg hc]; exact hK
      · intro j _ hj
        rw [if_neg]
        rintro ⟨hlt, hadj⟩
        rw [pathGraph_adj] at hadj
        rw [Fin.lt_def] at hlt
        apply hj; apply Fin.ext; simp only; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact hK
      · intro j _
        rw [if_neg]
        rintro ⟨hlt, hadj⟩
        rw [pathGraph_adj] at hadj
        rw [Fin.lt_def] at hlt
        have := j.isLt; omega
  have hone : (∑ i : Fin n, if i.val + 1 = m then D else 0) = D := by
    have : ∀ i : Fin n, (if i.val + 1 = m then D else 0) =
        if i = (⟨m - 1, by omega⟩ : Fin n) then D else 0 := by
      intro i
      congr 1
      apply propext
      rw [Fin.ext_iff]; simp only; omega
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq']
    simp
  calc _ ≤ ∑ i : Fin n, (1 + if i.val + 1 = m then D else 0) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = n + D := by rw [Finset.sum_add_distrib, hone]; simp

theorem mg107_inj (m : ℕ) {n : ℕ} (bs : Fin n) (H H' : SimpleGraph (Fin n)) (c c' : Prop)
    (hΦa : ∀ i j, (mg107_Phi m bs H c).Adj i j ↔ (mg107_Phi m bs H' c').Adj i j)
    (hAA : ∀ i j : Fin n, i.val < m → j.val < m → (H.Adj i j ↔ H'.Adj i j))
    (hAb : ∀ i : Fin n, i.val < m → (H.Adj i bs ↔ H'.Adj i bs)) (hc : c ↔ c') (hbs : bs.val = m) :
    H = H' := by
  have key : ∀ i j : Fin n, i.val ≤ j.val → (H.Adj i j ↔ H'.Adj i j) := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simp
    by_cases hj : j.val < m
    · exact hAA i j (by omega) hj
    by_cases hi : i.val < m
    · by_cases hjb : j = bs
      · subst hjb; exact hAb i hi
      · rw [← mg107_AB m bs H c i j hi (by omega) hjb, hΦa,
          mg107_AB m bs H' c' i j hi (by omega) hjb]
    · have e1 := mg107_BB m bs H c i j (by omega) (by omega) heq
      have e2 := mg107_BB m bs H' c' i j (by omega) (by omega) heq
      have e3 := hΦa i j
      rw [e1, e2] at e3
      by_cases hc2 : c'
      · have hc1 := hc.mpr hc2
        simp only [hc1, hc2, iff_true] at e3
        exact e3
      · have hc1 : ¬ c := fun h => hc2 (hc.mp h)
        simp only [hc1, hc2, iff_false] at e3
        exact not_iff_not.mp e3
  ext i j
  rcases le_total i.val j.val with h | h
  · exact key i j h
  · rw [H.adj_comm, H'.adj_comm]; exact key j i h

open OMA.S_mo_107202 in
theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  classical
  set m : ℕ := ⌈a⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hma : a + 1 ≤ (m : ℝ) := by
    rw [hmdef]; push_cast; linarith [Nat.le_ceil a]
  let K := (Fin m → Fin m → Bool) × (Fin m → Bool) × Bool
  refine ⟨Fintype.card K, m + 2, Fintype.card_pos, fun n hn => ?_⟩
  set D : ℝ := a * n with hD
  have hD0 : 0 ≤ D := by positivity
  let x : Fin n → ℝ := fun i => if i.val < m then (i.val : ℝ) else D + i.val
  have hxmono : StrictMono x := by
    intro i j hij
    rw [Fin.lt_def] at hij
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [x]
    split_ifs <;> linarith
  let p : Fin n → Plane := fun i => WithLp.toLp 2 ![x i, 0]
  have hd : ∀ i j, dist (p i) (p j) = |x i - x j| := by
    intro i j
    rw [EuclideanSpace.dist_eq]
    simp [p, Fin.sum_univ_two, Real.dist_eq]
    exact Real.sqrt_sq_eq_abs _
  have hp0 : ∀ i, p i 0 = x i := by intro i; simp [p]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j h
    have := congrArg (fun q : Plane => q 0) h
    simp only [hp0] at this
    exact hxmono.injective this
  · intro i; simp [p]
  have hmn : m < n := by omega
  let bs : Fin n := ⟨m, hmn⟩
  have hbs : bs.val = m := rfl
  have hgap : ∀ i j : Fin n, i.val < m → m ≤ j.val → D + 1 ≤ x j - x i := by
    intro i j hi hj
    have h1 : ¬ j.val < m := by omega
    simp only [x, if_pos hi, if_neg h1]
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (by omega : i.val + 1 ≤ j.val)
    linarith
  have hstep : ∀ i j : Fin n, j.val = i.val + 1 →
      |x i - x j| ≤ 1 + if i.val + 1 = m then D else 0 := by
    intro i j hij
    have hc : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
    simp only [x]
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
      first
      | omega
      | (rw [abs_le]; constructor <;> linarith)
  have hpath : (pathGraph n).IsTree := by
    have := mg107_path_tree (n - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hup := mg107_upper D hD0 m n hm1 hmn x p hd hstep
  let S := {i : Fin n | m ≤ i.val}
  have hexp : ∀ H : SimpleGraph (Fin n),
      expensive a p (mg107_Phi m bs H (H.induce S).Connected) := by
    intro H
    refine ⟨mg107_conn m bs hbs H, pathGraph n, hpath, fun T hTG hT => ?_⟩
    have hlow := mg107_lower D m n hmn bs hbs x p hd hgap _ T
      (mg107_noAA m bs hbs H _) hTG hT
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc a * weight p (pathGraph n) ≤ a * (n + D) := mul_le_mul_of_nonneg_left hup ha.le
      _ < (a + 1) * (D + 1) := by rw [hD]; nlinarith
      _ ≤ m * (D + 1) := mul_le_mul_of_nonneg_right hma (by linarith)
      _ ≤ weight p T := hlow
  let ι : Fin m → Fin n := Fin.castLE hmn.le
  let Ψ : SimpleGraph (Fin n) → {G : SimpleGraph (Fin n) // expensive a p G} × K := fun H =>
    (⟨mg107_Phi m bs H (H.induce S).Connected, hexp H⟩,
     (fun k l => decide (H.Adj (ι k) (ι l)), fun k => decide (H.Adj (ι k) bs),
      decide (H.induce S).Connected))
  have hinj : Function.Injective Ψ := by
    intro H H' h
    have hΦ : mg107_Phi m bs H (H.induce S).Connected =
        mg107_Phi m bs H' (H'.induce S).Connected := congrArg (fun z => z.1.val) h
    have hA : (fun k l => decide (H.Adj (ι k) (ι l))) =
        (fun k l => decide (H'.Adj (ι k) (ι l))) := congrArg (fun z => z.2.1) h
    have hB : (fun k => decide (H.Adj (ι k) bs)) =
        (fun k => decide (H'.Adj (ι k) bs)) := congrArg (fun z => z.2.2.1) h
    have hc : decide (H.induce S).Connected = decide (H'.induce S).Connected :=
      congrArg (fun z => z.2.2.2) h
    have hΦa : ∀ i j, (mg107_Phi m bs H (H.induce S).Connected).Adj i j ↔
        (mg107_Phi m bs H' (H'.induce S).Connected).Adj i j := fun i j => by rw [hΦ]
    have hAA : ∀ i j : Fin n, i.val < m → j.val < m → (H.Adj i j ↔ H'.Adj i j) := by
      intro i j hi hj
      have := congrFun (congrFun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [ι] using this
    have hAb : ∀ i : Fin n, i.val < m → (H.Adj i bs ↔ H'.Adj i bs) := by
      intro i hi
      have := congrFun hB ⟨i.val, hi⟩
      simpa [ι] using this
    exact mg107_inj m bs H H' _ _ hΦa hAA hAb (by simpa using hc) hbs
  have hcard := Fintype.card_le_of_injective Ψ hinj
  rw [Fintype.card_prod] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc _ ≤ _ := hcard
    _ = _ := mul_comm _ _
