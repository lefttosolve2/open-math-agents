import OMAReductions.R_oeis_a343419_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266134
/- Both sign bounds for the doubling conjecture. Part 1 proves the
   finite-set inequality using the least active shift and an explicit
   reversible encoding at the odd boundary. Part 2 lifts this injection
   back to the two signed profiles. No bounded search is needed. -/

namespace Low343
open scoped Classical
noncomputable section

def Common (a : ℕ) (D E F U : Finset ℕ) : Prop :=
  U ⊆ Finset.Ico 1 a ∧ F ⊆ U ∧
  (∀ u ∈ U, ∀ d ∈ D, d < u → u-d ∈ U) ∧
  (∀ u ∈ U, ∀ v ∈ U, ∀ e ∈ E, e < u+v → u+v-e ∈ U)

def Free (D E U : Finset ℕ) : Prop :=
  Disjoint U D ∧ (∀ u ∈ U, ∀ v ∈ U, u+v ∉ E)

def Small (a l : ℕ) (D U : Finset ℕ) : Prop :=
  2*l = a ∨ (∃ d ∈ D, d < l) ∨ (∃ u ∈ U, a-u < l)

-- The distance is capped at l. This also deals with the whole even case:
-- if the cap itself is attained then l+l=a is a forbidden sum.
theorem small (a l : ℕ) (D E F : Finset ℕ) (hl : 1 ≤ l) (ha : 2*l ≤ a)
    (hd : ∀ d ∈ D, 1 ≤ d) (he : ∀ e ∈ E, a ≤ e) (hea : a ∈ E) :
    let w := (Finset.Ico 1 a).powerset
    (w.filter fun U => Common a D E F U ∧ Free D E U ∧ Small a l D U).card ≤
    (w.filter fun U => Common a D E F U ∧ 1 ∈ U ∧ Small a l D U).card := by
  intro w
  let S (U : Finset ℕ) := insert l (D ∪ U.image (fun x => a-x))
  let δ (U : Finset ℕ) := (S U).min' (Finset.insert_nonempty _ _)
  have memδ (U : Finset ℕ) : δ U ∈ S U := Finset.min'_mem _ _
  have low (U : Finset ℕ) (x : ℕ) (hx : x ∈ S U) : δ U ≤ x :=
    Finset.min'_le _ _ hx
  have cap (U : Finset ℕ) : δ U ≤ l := low U l (Finset.mem_insert_self _ _)
  have leD (U : Finset ℕ) {d : ℕ} (h : d ∈ D) : δ U ≤ d :=
    low U _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have leU (U : Finset ℕ) {u : ℕ} (h : u ∈ U) : δ U ≤ a-u :=
    low U _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun x => a-x) h)))
  have positive (U : Finset ℕ) (H : Common a D E F U) : 1 ≤ δ U := by
    have h := memδ U
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | h | ⟨u, hu, h⟩
    · omega
    · exact hd _ h
    · have := Finset.mem_Ico.mp (H.1 hu)
      omega
  have absent (U : Finset ℕ) (H : Common a D E F U)
      (R : Free D E U) (Q : Small a l D U) : δ U ∉ U := by
    intro hδ
    have h := memδ U
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | h | ⟨u, hu, h⟩
    · rcases Q with heq | ⟨d, hD, hdlt⟩ | ⟨u, hu, hult⟩
      · exact R.2 _ hδ _ hδ ((show a = δ U + δ U by omega) ▸ hea)
      · have := leD U hD
        omega
      · have := leU U hu
        omega
    · exact Finset.disjoint_left.mp R.1 hδ h
    · have := Finset.mem_Ico.mp (H.1 hu)
      exact R.2 _ hδ _ hu ((show a = δ U + u by omega) ▸ hea)
  let pick (U : Finset ℕ) := if 1 ∈ U then δ U else 1
  let add (U : Finset ℕ) := insert (pick U) U
  have bound (U : Finset ℕ) (H : Common a D E F U) :
      1 ≤ pick U ∧ pick U ≤ δ U := by
    have := positive U H
    unfold pick
    split <;> omega
  have fixed (U : Finset ℕ) (H : Common a D E F U) : δ (add U) = δ U := by
    have hb := bound U H
    have hc := cap U
    apply le_antisymm
    · apply low
      have h := memδ U
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h ⊢
      rcases h with h | h | ⟨u, hu, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨u, Finset.mem_insert_of_mem hu, h⟩)
    · have h := memδ (add U)
      simp only [S, add, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h ⊢
      rcases h with h | h | ⟨u, (hu | hu), h⟩
      · omega
      · exact leD _ h
      · omega
      · have := leU U hu
        omega
  have keeps (U : Finset ℕ) (H : Common a D E F U) :
      Common a D E F (add U) := by
    have hb := bound U H
    have hc := cap U
    refine ⟨?_, Finset.Subset.trans H.2.1 (Finset.subset_insert _ _), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Ico.mpr ⟨hb.1, by omega⟩
      · exact H.1 hx
    · intro u hu d hD hlt
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have := leD U hD
        omega
      · exact Finset.mem_insert_of_mem (H.2.2.1 _ hu _ hD hlt)
    · intro u hu v hv e hE hlt
      have hbase := he _ hE
      rcases Finset.mem_insert.mp hu with rfl | hu <;>
        rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · have := leU U hv
        omega
      · have := leU U hu
        omega
      · exact Finset.mem_insert_of_mem (H.2.2.2 _ hu _ hv _ hE hlt)
  let undo (V : Finset ℕ) := V.erase (if δ V ∈ V then δ V else 1)
  have inv (U : Finset ℕ) (H : Common a D E F U)
      (R : Free D E U) (Q : Small a l D U) : undo (add U) = U := by
    have hmiss := absent U H R Q
    have hchoice : (if δ (add U) ∈ add U then δ (add U) else 1) = pick U := by
      rw [fixed U H]
      by_cases h1 : 1 ∈ U
      · simp [add, pick, h1]
      · by_cases hd1 : δ U = 1
        · simp [add, pick, h1, hd1]
        · simp [add, pick, h1, hd1, hmiss]
    unfold undo
    rw [hchoice]
    apply Finset.erase_insert
    unfold pick
    split
    · exact hmiss
    · assumption
  apply Finset.card_le_card_of_injOn add
  · intro U hU
    obtain ⟨_, H, _, Q⟩ := Finset.mem_filter.mp hU
    have Hnew := keeps U H
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Hnew.1, Hnew, ?_, ?_⟩
    · by_cases h1 : 1 ∈ U <;> simp [add, pick, h1]
    · rcases Q with heq | hD | ⟨u, hu, hlt⟩
      · exact Or.inl heq
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr ⟨u, Finset.mem_insert_of_mem hu, hlt⟩)
  · intro U hU V hV heq
    obtain ⟨_, H, R, Q⟩ := Finset.mem_filter.mp hU
    obtain ⟨_, K, R2, Q2⟩ := Finset.mem_filter.mp hV
    exact (inv U H R Q).symm.trans ((congrArg undo heq).trans (inv V K R2 Q2))

def Need (a l : ℕ) (D E F U : Finset ℕ) : Prop :=
  ¬ Small a l D U ∧ Common a D E F U ∧ Free D E U ∧ 1 ∉ U ∧ Free D E (insert 1 U)

def Pay (a l : ℕ) (D E F V : Finset ℕ) : Prop :=
  ¬ Small a l D (insert 1 V) ∧ Common a D E F (insert 1 V) ∧ 1 ∉ V ∧
    ¬ (Common a D E F V ∧ Free D E V) ∧ ¬ Free D E (insert 1 V)

def Hard (k : ℕ) : Prop :=
  ∀ (D E F : Finset ℕ), (∀ d ∈ D, k+2 ≤ d) → (∀ e ∈ E, 2*k+1 ≤ e) →
    2*k+1 ∈ E → 2*k+2 ∉ E → F ⊆ Finset.Ico 2 k →
    ∃ f : Finset ℕ → Finset ℕ,
      (∀ U, Need (2*k+1) (max 1 (k-2)) D E F U → Pay (2*k+1) (max 1 (k-2)) D E F (f U)) ∧
      Set.InjOn f {U | Need (2*k+1) (max 1 (k-2)) D E F U}

def LEcount : Prop :=
  ∀ (a : ℕ) (D E F : Finset ℕ), 2 ≤ a → (∀ d ∈ D, 1 ≤ d) →
    (∀ e ∈ E, a ≤ e) → a ∈ E →
    let w := (Finset.Ico 1 a).powerset
    (w.filter fun U => Common a D E F U ∧ Free D E U).card ≤
      (w.filter fun U => Common a D E F U ∧ 1 ∈ U).card

private lemma common_insert_one {a : ℕ} {D E F U : Finset ℕ} (ha : 2 ≤ a)
    (hD : ∀ d ∈ D, 1 ≤ d) (hE : ∀ e ∈ E, a ≤ e) (hu : Common a D E F U) :
    Common a D E F (insert 1 U) := by
  refine ⟨?_,Finset.Subset.trans hu.2.1 (Finset.subset_insert _ _),?_,?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    · exact hu.1 h
  · intro x hx d hd hdx
    rcases Finset.mem_insert.mp hx with rfl | h
    · have := hD _ hd
      omega
    · exact Finset.mem_insert_of_mem (hu.2.2.1 x h d hd hdx)
  · intro x hx y hy e he hes
    have := hE _ he
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · omega
    · have := Finset.mem_Ico.mp (hu.1 hy)
      omega
    · have := Finset.mem_Ico.mp (hu.1 hx)
      omega
    · exact Finset.mem_insert_of_mem (hu.2.2.2 x hx y hy e he hes)

private lemma notSmall_insert_one {a l : ℕ} {D U : Finset ℕ} (ha : l < a)
    (h : ¬Small a l D U) : ¬Small a l D (insert 1 U) := by
  rintro (e | hh | ⟨u,hu,he⟩)
  · exact h (Or.inl e)
  · exact h (Or.inr (Or.inl hh))
  · rcases Finset.mem_insert.mp hu with rfl | hu
    · omega
    · exact h (Or.inr (Or.inr ⟨u,hu,he⟩))

private lemma eq_insert_one {U V : Finset ℕ} (hu : 1 ∉ U) (hv : 1 ∉ V)
    (e : insert 1 U = insert 1 V) : U = V := by
  simpa only [Finset.erase_insert hu,Finset.erase_insert hv] using
    congrArg (fun S : Finset ℕ => S.erase 1) e

private lemma no_special_collision {a : ℕ} {D E F U V : Finset ℕ}
    (hu : Common a D E F U) (hfu : Free D E U) (hv : 1 ∉ V)
    (hbad : ¬(Common a D E F V ∧ Free D E V))
    (hbad' : ¬Free D E (insert 1 V)) (e : insert 1 U = insert 1 V) : False := by
  by_cases h1 : 1 ∈ U
  · rw [Finset.insert_eq_of_mem h1] at e
    exact hbad' (e ▸ hfu)
  · obtain rfl := eq_insert_one h1 hv e
    exact hbad ⟨hu,hfu⟩

private lemma ordinary_inj {D E U V : Finset ℕ} (hu : Free D E U) (hv : Free D E V)
    (hx : ¬(1 ∉ U ∧ Free D E (insert 1 U)))
    (hy : ¬(1 ∉ V ∧ Free D E (insert 1 V)))
    (e : insert 1 U = insert 1 V) : U = V := by
  by_cases h1 : 1 ∈ U
  · rw [Finset.insert_eq_of_mem h1] at e
    by_cases h2 : 1 ∈ V
    · rwa [Finset.insert_eq_of_mem h2] at e
    · exact (hy ⟨h2,e ▸ hu⟩).elim
  · by_cases h2 : 1 ∈ V
    · rw [Finset.insert_eq_of_mem h2] at e
      exact (hx ⟨h1,e.symm ▸ hv⟩).elim
    · exact eq_insert_one h1 h2 e

private lemma easy_odd (k : ℕ) (hk : 1 ≤ k) (D E F : Finset ℕ)
    (he : ∀ e ∈ E, 2*k+1 ≤ e) (hea : 2*k+1 ∈ E)
    (easy : (∃ d ∈ D, d ≤ k+1) ∨ 2*k+2 ∈ E ∨ (∃ t ∈ F, k ≤ t)) :
    ∃ f : Finset ℕ → Finset ℕ,
      (∀ U, Need (2*k+1) k D E F U → Pay (2*k+1) k D E F (f U)) ∧
      Set.InjOn f {U | Need (2*k+1) k D E F U} := by
  let t := if k ∈ D then k else k+1
  let f := fun U : Finset ℕ => insert t U
  have facts : ∀ U, Need (2*k+1) k D E F U →
      (∀ d ∈ D, k ≤ d) ∧ (∀ u ∈ U, u ≤ k) ∧ 2 ≤ t ∧ t ≤ k+1 ∧ t ∉ U := by
    intro U h
    obtain ⟨hn,hu,hf,h1,hf1⟩ := h
    have hd : ∀ d ∈ D, k ≤ d := by
      intro d h
      exact Nat.le_of_not_gt (fun hlt => hn (Or.inr (Or.inl ⟨d,h,hlt⟩)))
    have hb : ∀ u ∈ U, u ≤ k := by
      intro u h
      have hlt : ¬ (2*k+1-u < k) := fun hlt => hn (Or.inr (Or.inr ⟨u,h,hlt⟩))
      by_contra! hbig
      have hres := hu.2.2.2 u h u h (2*k+1) hea (by omega)
      rw [show u+u-(2*k+1) = 1 by omega] at hres
      exact h1 hres
    refine ⟨hd,hb,?_⟩
    unfold t
    split
    · next hkd =>
        have hne : k ≠ 1 := by
          intro e
          exact Finset.disjoint_left.mp hf1.1 (Finset.mem_insert_self _ _) (e ▸ hkd)
        exact ⟨by omega,by omega,fun h => Finset.disjoint_left.mp hf.1 h hkd⟩
    · exact ⟨by omega,le_rfl,fun h => (Nat.not_succ_le_self k) (hb _ h)⟩
  refine ⟨f, ?_, ?_⟩
  · intro U h
    obtain ⟨hd,hb,ht,ht',hmiss⟩ := facts U h
    obtain ⟨hn,hu,hf,h1,hf1⟩ := h
    have hv : ∀ z ∈ insert 1 (f U), 1 ≤ z ∧ z ≤ k+1 := by
      intro z hz
      simp only [f, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      · exact ⟨(Finset.mem_Ico.mp (hu.1 hz)).1, Nat.le.step (hb _ hz)⟩
    have notFree : ¬ Free D E (f U) := by
      intro hfree
      have tmem : t ∈ f U := Finset.mem_insert_self _ _
      by_cases hkD : k ∈ D
      · have hh : t = k := if_pos hkD
        exact Finset.disjoint_left.mp hfree.1 tmem (hh.symm ▸ hkD)
      have ht1 : t = k+1 := if_neg hkD
      rcases easy with ⟨d,hD,hle⟩ | he2 | ⟨z,hz,hkz⟩
      · have hd' := hd _ hD
        have hn' : d ≠ k := by intro h'; exact hkD (h' ▸ hD)
        have heq : d = t := by omega
        exact Finset.disjoint_left.mp hfree.1 tmem (heq ▸ hD)
      · apply hfree.2 t tmem t tmem
        rwa [show t+t = 2*k+2 by omega]
      · have hzu := hu.2.1 hz
        have := hb _ hzu
        apply hfree.2 t tmem z (Finset.mem_insert_of_mem hzu)
        rwa [show t+z = 2*k+1 by omega]
    refine ⟨?_,?_,?_,fun h => notFree h.2,?_⟩
    · rintro (heq | ⟨d,hD,hlt⟩ | ⟨z,hz,hlt⟩)
      · omega
      · have := hd _ hD
        omega
      · have := hv _ hz
        omega
    · refine ⟨?_,?_,?_,?_⟩
      · intro z hz
        have := hv _ hz
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · intro z hz
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hu.2.1 hz))
      · intro z hz d hD hl
        have := hv _ hz
        have := hd _ hD
        rw [show z-d = 1 by omega]
        exact Finset.mem_insert_self _ _
      · intro z hz w hw e he' hl
        have := hv _ hz
        have := hv _ hw
        have := he _ he'
        rw [show z+w-e = 1 by omega]
        exact Finset.mem_insert_self _ _
    · intro h1'
      rcases Finset.mem_insert.mp h1' with eq | hh
      · omega
      · exact h1 hh
    · intro h
      apply notFree
      refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
      · intro z hz hd'
        exact Finset.disjoint_left.mp h.1 (Finset.mem_insert_of_mem hz) hd'
      · intro z hz w hw
        exact h.2 _ (Finset.mem_insert_of_mem hz) _ (Finset.mem_insert_of_mem hw)
  · intro U h V hv eq
    have hm := (facts U h).2.2.2.2
    have hm' := (facts V hv).2.2.2.2
    simpa only [f, Finset.erase_insert hm, Finset.erase_insert hm'] using
      congrArg (fun X : Finset ℕ => X.erase t) eq

/-- With the small distances already counted, the only collision of
    U ↦ insert 1 U is between U and insert 1 U. A Need set is the
    former member of such a pair. A Pay set has no ordinary preimage. -/
private theorem cover_low (a l : ℕ) (D E F : Finset ℕ)
    (hl : 1 ≤ l) (ha : 2*l ≤ a)
    (hd : ∀ d ∈ D, 1 ≤ d) (he : ∀ e ∈ E, a ≤ e) (hea : a ∈ E)
    (cover : ∃ f : Finset ℕ → Finset ℕ,
      (∀ U, Need a l D E F U → Pay a l D E F (f U)) ∧
      Set.InjOn f {U | Need a l D E F U}) :
    let w := (Finset.Ico 1 a).powerset
    (w.filter fun U => Common a D E F U ∧ Free D E U).card ≤
      (w.filter fun U => Common a D E F U ∧ 1 ∈ U).card := by
  intro w
  obtain ⟨f,hf,hfi⟩ := cover
  let S := w.filter fun U => Common a D E F U ∧ Free D E U
  let T := w.filter fun U => Common a D E F U ∧ 1 ∈ U
  let P := Small a l D
  have hsm : (S.filter P).card ≤ (T.filter P).card := by
    simpa only [S,T,P,w,Finset.filter_filter,and_assoc] using
      small a l D E F hl ha hd he hea
  let g := fun U => if Need a l D E F U then insert 1 (f U) else insert 1 U
  have hbig : (S.filter fun U => ¬P U).card ≤ (T.filter fun U => ¬P U).card := by
    apply Finset.card_le_card_of_injOn g
    · intro U hu
      obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hu
      have hc := (Finset.mem_filter.mp hS).2.1
      have gt : Common a D E F (g U) ∧ 1 ∈ g U ∧ ¬ P (g U) := by
        unfold g
        split
        · next h =>
            have hp := hf U h
            exact ⟨hp.2.1, Finset.mem_insert_self _ _, hp.1⟩
        · exact ⟨common_insert_one (by omega) hd he hc,
            Finset.mem_insert_self _ _, notSmall_insert_one (by omega) hn⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr gt.1.1,gt.1,gt.2.1⟩,gt.2.2⟩
    · intro U hu V hv huv
      obtain ⟨hU,nu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hV,nv⟩ := Finset.mem_filter.mp hv
      obtain ⟨_,cu,ru⟩ := Finset.mem_filter.mp hU
      obtain ⟨_,cv,rv⟩ := Finset.mem_filter.mp hV
      unfold g at huv
      split at huv <;> split at huv
      · next su sv =>
          exact hfi su sv (eq_insert_one (hf U su).2.2.1 (hf V sv).2.2.1 huv)
      · next su _ =>
          obtain ⟨_,_,h1,h2,h3⟩ := hf _ su
          exact (no_special_collision cv rv h1 h2 h3 huv.symm).elim
      · next _ sv =>
          obtain ⟨_,_,h1,h2,h3⟩ := hf _ sv
          exact (no_special_collision cu ru h1 h2 h3 huv).elim
      · next su sv =>
          exact ordinary_inj ru rv (fun h => su ⟨nu,cu,ru,h⟩)
            (fun h => sv ⟨nv,cv,rv,h⟩) huv
  change S.card ≤ T.card
  rw [← Finset.card_filter_add_card_filter_not (s := S) P,
      ← Finset.card_filter_add_card_filter_not (s := T) P]
  exact Nat.add_le_add hsm hbig

theorem lecount_of_hard (hh : ∀ k : ℕ, 1 ≤ k → Hard k) : LEcount := by
  intro a D E F ha hd he hea w
  by_cases h1 : 1 ∈ F
  · apply Finset.card_le_card
    intro U hu
    obtain ⟨hw,hc,_⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hw,hc,hc.2.1 h1⟩
  by_cases h0 : 0 ∈ F
  · apply Finset.card_le_card
    intro U hu
    have h := (Finset.mem_filter.mp hu).2.1
    have := Finset.mem_Ico.mp (h.1 (h.2.1 h0))
    omega
  let k := a/2
  have hk : 1 ≤ k := by unfold k; omega
  have hka : 2*k ≤ a := by unfold k; omega
  by_cases hpar : 2*k = a
  · apply cover_low a k D E F hk hka hd he hea
    exact ⟨id,fun _ h => (h.1 (Or.inl hpar)).elim,fun _ _ _ _ h => h⟩
  have ho : a = 2*k+1 := by have hk' : k = a/2 := rfl; omega
  by_cases easy : (∃ d ∈ D, d ≤ k+1) ∨ 2*k+2 ∈ E ∨ (∃ t ∈ F, k ≤ t)
  · apply cover_low a k D E F hk hka hd he hea
    have hE : ∀ e ∈ E, 2*k+1 ≤ e := by rwa [← ho]
    have hmem : 2*k+1 ∈ E := by rwa [← ho]
    rw [ho]
    exact easy_odd k hk D E F hE hmem easy
  · apply cover_low a (max 1 (k-2)) D E F (by omega) (by omega) hd he hea
    have hD : ∀ d ∈ D, k+2 ≤ d := by
      intro d h
      by_contra! hlt
      exact easy (Or.inl ⟨d,h,by omega⟩)
    have hE : ∀ e ∈ E, 2*k+1 ≤ e := by rwa [← ho]
    have hmem : 2*k+1 ∈ E := by rwa [← ho]
    have hmiss : 2*k+2 ∉ E := fun h => easy (Or.inr (Or.inl h))
    have hF : F ⊆ Finset.Ico 2 k := by
      intro t ht
      have hne0 : t ≠ 0 := by rintro rfl; exact h0 ht
      have hne1 : t ≠ 1 := by rintro rfl; exact h1 ht
      have hlt : t < k := Nat.lt_of_not_ge (fun h => easy (Or.inr (Or.inr ⟨t,ht,h⟩)))
      exact Finset.mem_Ico.mpr ⟨by omega,hlt⟩
    rw [ho]
    exact hh k hk D E F hD hE hmem hmiss hF

private lemma low_limit {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) {D E F U : Finset ℕ}
    (ha : 2*k+1 ∈ E) (h : Need (2*k+1) (max 1 (k-2)) D E F U) :
    ∀ x ∈ U, 2 ≤ x ∧ x ≤ k := by
  obtain ⟨ns,hu,hf,hn,_⟩ := h
  have r (x) (hx : x ∈ U) : 2 ≤ x ∧ x ≤ k+3 ∧ x ≤ 2*k := by
    have t := Finset.mem_Ico.mp (hu.1 hx)
    have hne : x ≠ 1 := fun e => hn (e ▸ hx)
    have b : ¬(2*k+1 - x < max 1 (k-2)) := fun e => ns (.inr (.inr ⟨x,hx,e⟩))
    omega
  have cl (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) (hl : 2*k+1 < x+y) :=
    hu.2.2.2 x hx y hy (2*k+1) ha hl
  have no (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) : x+y ≠ 2*k+2 := by
    intro e
    have t := cl _ _ hx hy (by omega)
    exact hn ((show x+y-(2*k+1)=1 by omega) ▸ t)
  have miss : k+1 ∉ U := fun h => no _ _ h h (by omega)
  have no2 : k+2 ∉ U := by
    intro h
    have := r _ h
    have e : 3 ∈ U := by
      convert cl _ _ h h (by omega) using 1; omega
    have e1 : 3 ≠ k+1 := fun en => miss (en ▸ e)
    have e2 := no _ _ h e
    have e3 : k+2+3 ≠ 2*k+1 := by
      intro h'
      exact hf.2 _ h _ e (h'.symm ▸ ha)
    omega
  have no3 : k+3 ∉ U := by
    intro h
    have := r _ h
    have e : 5 ∈ U := by
      convert cl _ _ h h (by omega) using 1; omega
    have e1 : 5 ≠ k+1 := fun en => miss (en ▸ e)
    have e2 : 5 ≠ k+2 := fun en => no2 (en ▸ e)
    omega
  intro x hx
  have := r x hx
  have e1 : x ≠ k+1 := fun en => miss (en ▸ hx)
  have e2 : x ≠ k+2 := fun en => no2 (en ▸ hx)
  have e3 : x ≠ k+3 := fun en => no3 (en ▸ hx)
  omega

private def tinyMap (k : ℕ) (U : Finset ℕ) : Finset ℕ :=
  if k ∈ U then insert (k+1) U
  else if k = 1 then {2}
  else if k = 2 then {2,3,4}
  else if k = 3 then (if 2 ∈ U then {2,3,4,5} else {2,3,5})
  else insert 6 (insert 3 (if 3 ∈ U then U else insert 4 U))

private lemma tiny_low {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) {U : Finset ℕ}
    (r : ∀ x ∈ U, 2 ≤ x ∧ x ≤ k) :
    U ⊆ tinyMap k U ∧ (∀ x ∈ tinyMap k U, 2 ≤ x ∧ x ≤ 2*k ∧ x ≤ k+2) ∧
    (∃ x ∈ insert 1 (tinyMap k U), ∃ y ∈ insert 1 (tinyMap k U), x+y = 2*k+1 ∧
      (x ≠ 1 ∨ k = 1) ∧ (y ≠ 1 ∨ k = 1)) ∧
    (k = 1 → 2 ∈ tinyMap k U) ∧
    (∀ x ∈ tinyMap k U, ∀ y ∈ tinyMap k U, ∀ e : ℕ, 2*k+1 ≤ e → e ≠ 2*k+2 →
      e+2 ≤ x+y → x+y-e ∈ tinyMap k U) := by
  by_cases h : k ∈ U
  · rw [tinyMap, if_pos h]
    have b : ∀ x ∈ insert (k+1) U, 2 ≤ x ∧ x ≤ k+1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hh
      · omega
      · have := r _ hh
        omega
    refine ⟨Finset.subset_insert _ _, fun x hx => ?_, ⟨k, by simp [h], k+1,by simp,
      by omega, by omega,by omega⟩, ?_, ?_⟩
    · have := b _ hx
      omega
    · intro e
      subst k
      simp
    · intro x hx y hy e he _ ht
      have := b _ hx
      have := b _ hy
      omega
  have s (x) (hx : x ∈ U) : 2 ≤ x ∧ x < k := by
    have := r _ hx
    have e : x ≠ k := fun he => h (he ▸ hx)
    omega
  rw [tinyMap, if_neg h]
  interval_cases k
  · simp only [if_true, Finset.mem_singleton]
    refine ⟨fun x hx => ?_, ?_, ⟨1,by simp,2,by simp,by decide,by decide,by decide⟩,by simp,?_⟩
    · have := s _ hx
      omega
    · intros; omega
    · intros; omega
  · simp only [show (2:ℕ) ≠ 1 by omega, if_false, if_true, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun x hx => ?_, ?_, ⟨2,by simp,3,by simp,by decide,by decide,by decide⟩,by simp,?_⟩
    · have := s _ hx
      omega
    · intros; omega
    · intros; omega
  · simp only [show (3:ℕ) ≠ 1 by omega,show (3:ℕ) ≠ 2 by omega,if_false,if_true]
    split <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;>
      refine ⟨fun x hx => ?_, ?_, ⟨2,by simp,5,by simp,by decide,by decide,by decide⟩,by simp,?_⟩
    all_goals first | (have := s _ hx; simp only [Finset.mem_insert,Finset.mem_singleton]; omega) | (intros; omega)
  · simp only [show (4:ℕ) ≠ 1 by omega,show (4:ℕ) ≠ 2 by omega,show (4:ℕ) ≠ 3 by omega,if_false]
    split <;> simp only [Finset.mem_insert] <;>
      refine ⟨fun x hx => by simp [hx], ?_, ⟨3,by simp,6,by simp,by decide,by decide,by decide⟩,by simp,?_⟩
    all_goals
      intros
      have bd : ∀ x ∈ U, 2 ≤ x ∧ x < 4 := s
      grind

private lemma tiny_inj {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) {U V : Finset ℕ}
    (r : ∀ x ∈ U, 2 ≤ x ∧ x ≤ k) (s : ∀ x ∈ V, 2 ≤ x ∧ x ≤ k)
    (he : tinyMap k U = tinyMap k V) : U = V := by
  have big (S : Finset ℕ) (u : k ∈ S) (su : ∀ x ∈ S, 2 ≤ x ∧ x ≤ k) :
      k+2 ∉ tinyMap k S := by
    rw [tinyMap,if_pos u]
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · omega
    · have := su _ h
      omega
  have sml (S : Finset ℕ) (u : k ∉ S) (k2 : 2 ≤ k) : k+2 ∈ tinyMap k S := by
    rw [tinyMap,if_neg u]
    interval_cases k <;> simp
    split <;> simp
  by_cases a : k ∈ U
  · have k2 := (r _ a).1
    have b : k ∈ V := by
      by_contra y
      exact big _ a r (he.symm ▸ sml _ y k2)
    rw [tinyMap,if_pos a,tinyMap,if_pos b] at he
    ext x
    have e : x ∈ insert (k+1) U ↔ x ∈ insert (k+1) V := by rw [he]
    simp only [Finset.mem_insert] at e
    grind
  have b : k ∉ V := by
    intro q
    exact big _ q s (he ▸ sml _ a (s _ q).1)
  rw [tinyMap, if_neg a,tinyMap,if_neg b] at he
  ext t
  have low : t ∈ U ∨ t ∈ V → 2 ≤ t ∧ t < k := by
    rintro (h|h)
    · have := r _ h
      have : t ≠ k := fun e => a (e ▸ h)
      omega
    · have := s _ h
      have : t ≠ k := fun e => b (e ▸ h)
      omega
  by_cases h : t ∈ U ∨ t ∈ V
  · have := low h
    have ee (i) : i ∈ tinyMap k U ↔ i ∈ tinyMap k V := by
      rw [tinyMap,if_neg a,tinyMap,if_neg b,he]
    have ee2 := ee 2
    have ee4 := ee 4
    interval_cases k
    · omega
    · omega
    · have e : t=2 := by omega
      subst t
      by_cases u : 2 ∈ U <;> by_cases v : 2 ∈ V <;> simp [tinyMap,a,b,u,v] at ee4 ⊢
    · have e : t=2 ∨ t=3 := by omega
      rcases e with rfl|rfl
      · by_cases u : 3 ∈ U <;> by_cases v : 3 ∈ V <;> simpa [tinyMap,a,b,u,v] using ee2
      · by_cases u : 3 ∈ U <;> by_cases v : 3 ∈ V <;> simp [tinyMap,a,b,u,v] at ee4 ⊢
  · tauto

theorem hardTiny (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) : Hard k := by
  intro D E F hd he ha hg _
  refine ⟨tinyMap k,?_,?_⟩
  · intro U h
    have r := low_limit hk hk' ha h
    obtain ⟨su,up,⟨x,hx,y,hy,e,xx,yy⟩,two,cl⟩ := tiny_low hk hk' r
    let V := tinyMap k U
    have bd (i) (hi : i ∈ insert 1 V) : 1 ≤ i ∧ i ≤ 2*k ∧ i ≤ k+2 := by
      rcases Finset.mem_insert.mp hi with rfl|hu
      · omega
      · have := up _ hu
        omega
    have t0 : 1 ∉ V := fun hh => by have := up _ hh; omega
    refine ⟨?_,⟨?_,?_,?_,?_⟩,t0,?_,?_⟩
    · rintro (eq|⟨d,hm,lt⟩|⟨i,hi,lt⟩)
      · omega
      · have := hd _ hm
        omega
      · have := bd _ hi
        omega
    · intro i hi
      have := bd _ hi
      exact Finset.mem_Ico.mpr (by omega)
    · intro i hi
      exact Finset.mem_insert_of_mem (su (h.2.1.2.1 hi))
    · intro i hi d hmem lt
      have := hd _ hmem
      have := bd _ hi
      omega
    · intro i hi j hj m hm lt
      by_cases one : i+j-m=1
      · rw [one]
        exact Finset.mem_insert_self _ _
      have mi := he _ hm
      have a1 := bd _ hi
      have a2 := bd _ hj
      have ng : m ≠ 2*k+2 := fun em => hg (em ▸ hm)
      rcases Finset.mem_insert.mp hi with rfl|i'
      · omega
      rcases Finset.mem_insert.mp hj with rfl|j'
      · omega
      exact Finset.mem_insert_of_mem (cl i i' j j' m mi ng (by omega))
    · rintro ⟨hh,ff⟩
      by_cases k1 : k = 1
      · have g := hh.2.2.2 2 (two k1) 2 (two k1) (2*k+1) ha (by omega)
        exact t0 ((show 2+2-(2*k+1)=1 by omega) ▸ g)
      exact ff.2 _ ((Finset.mem_insert.mp hx).resolve_left (xx.resolve_right k1))
        _ ((Finset.mem_insert.mp hy).resolve_left (yy.resolve_right k1)) (by rw [e]; exact ha)
    · exact fun ff => ff.2 x hx y hy (by rw [e]; exact ha)
  · intro U h V t e
    exact tiny_inj hk hk' (low_limit hk hk' ha h) (low_limit hk hk' ha t) e

section
open Finset

def OddPay (k : ℕ) (U : Finset ℕ) : Prop :=
  ((k ∈ U ∧ k+1 ∈ U) ∨ (k-1 ∈ U ∧ k+2 ∈ U) ∨ (k-2 ∈ U ∧ k+3 ∈ U)) ∧
  3 ∈ U ∧ (k+1 ∈ U → 2 ∈ U) ∧
  ((k+3 ∉ U ∧ k+2 ∈ U ∧ (k ∈ U ∨ k+1 ∈ U)) ∨
   (k+3 ∈ U ∧ (k-1 ∈ U ∨ k+1 ∈ U) ∧ 2 ∈ U ∧ 5 ∈ U ∧ (k+2 ∈ U → 4 ∈ U)))

/-- The low bits to delete are determined by the four high bits
    and, in three pairs of rows, by the marker at k-2. -/
private def lowDeletes (k : ℕ) (V : Finset ℕ) : Finset ℕ :=
  if k+3 ∈ V then
    if k+2 ∈ V then
      if k ∈ V then
        if k+1 ∈ V then {4,5}
        else if 8 ≤ k ∧ k-2 ∈ V then {3,5} else {5}
      else if k+1 ∈ V then
        if k-2 ∈ V then {3,5,k-2} else {3,4,5}
      else if 8 ≤ k ∧ k-2 ∈ V then {3,4,5} else {5,k-1}
    else if k ∈ V then
      if k+1 ∈ V then ∅ else {3}
    else if k+1 ∈ V then {5} else {3,k-2}
  else if k ∈ V then
    if k+1 ∈ V then {2} else {3,k-1}
  else {2,3}

private def lowRecover (k : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (V.filter fun t => t < k) \ lowDeletes k V

private lemma table_row {T : Finset ℕ} {k : ℕ} (ht : T ⊆ Ico 2 k) (L H : Finset ℕ)
    (hl : ∀ t ∈ L, 2 ≤ t ∧ t < k ∧ t ∉ T)
    (hh : ∀ t ∈ H, k ≤ t ∧ t ≤ k+3)
    (hk : 5 ≤ k)
    (hr : lowDeletes k (T ∪ L ∪ H) = L)
    (hp : OddPay k (T ∪ L ∪ H)) :
    ∃ V, T ⊆ V ∧ V ⊆ Icc 2 (k+3) ∧ OddPay k V ∧ lowRecover k V = T := by
  refine ⟨T ∪ L ∪ H, fun _ ha => mem_union_left _ (mem_union_left _ ha), ?_, hp, ?_⟩
  · intro t hm
    rw [mem_Icc]
    rcases mem_union.mp hm with h | h
    · rcases mem_union.mp h with h | h
      · have := mem_Ico.mp (ht h)
        omega
      · have := hl _ h
        omega
    · have := hh _ h
      omega
  · ext t
    rw [lowRecover, hr, mem_sdiff, mem_filter, mem_union, mem_union]
    constructor
    · rintro ⟨⟨(h | h) | h, hlt⟩, hn⟩
      · exact h
      · contradiction
      · exact False.elim (Nat.not_lt_of_le (hh _ h).1 hlt)
    · intro h
      exact ⟨⟨Or.inl (Or.inl h), (mem_Ico.mp (ht h)).2⟩, fun hm => (hl _ hm).2.2 h⟩

set_option maxHeartbeats 3200000 in
private lemma table_exists (k : ℕ) (hk : 5 ≤ k) (T : Finset ℕ) (ht : T ⊆ Ico 2 k) :
    ∃ V, T ⊆ V ∧ V ⊆ Icc 2 (k+3) ∧ OddPay k V ∧ lowRecover k V = T := by
  have up {t} (h : k ≤ t) : t ∉ T := fun m => Nat.not_lt_of_le h (mem_Ico.mp (ht m)).2
  have hw : k ∉ T := up le_rfl
  have hx : k+1 ∉ T := up (by omega)
  have hy : k+2 ∉ T := up (by omega)
  have hz : k+3 ∉ T := up (by omega)
  by_cases hq : 3 ∈ T
  · by_cases hp : 2 ∉ T
    · refine table_row ht {2} {k,k+1,k+2} ?_ ?_ hk ?_ ?_
      · simp only [mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hp := not_not.mp hp
    by_cases hs : 5 ∈ T ∨ k = 5
    · refine table_row ht ∅ {k,k+1,k+3} ?_ ?_ hk ?_ ?_
      · simp only [notMem_empty]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton, notMem_empty]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton, notMem_empty]; grind only
    push Not at hs
    obtain ⟨hs, hk6⟩ := hs
    by_cases hi : k-2 ∈ T
    · refine table_row ht {5} {k+1,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    by_cases hr : 4 ∉ T
    · refine table_row ht {4,5} {k,k+1,k+2,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hr := not_not.mp hr
    by_cases hj : k-1 ∉ T
    · refine table_row ht {5,k-1} {k+2,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hj := not_not.mp hj
    refine table_row ht {5} {k,k+2,k+3} ?_ ?_ hk ?_ ?_
    · simp only [mem_singleton]; grind only
    · simp only [mem_insert, mem_singleton]; grind only
    · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
    · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
  · by_cases hj : k-1 ∉ T
    · refine table_row ht {3,k-1} {k,k+2} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hj := not_not.mp hj
    by_cases hp : 2 ∉ T
    · refine table_row ht {2,3} {k+1,k+2} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hp := not_not.mp hp
    by_cases hk5 : k = 5
    · refine table_row ht {3} {k,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    by_cases hb : 5 ∈ T ∨ k-2 = 5
    · by_cases hi : k-2 ∉ T
      · refine table_row ht {3,k-2} {k+3} ?_ ?_ hk ?_ ?_
        · simp only [mem_insert, mem_singleton]; grind only
        · simp only [mem_singleton]; grind only
        · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
        · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
      replace hi := not_not.mp hi
      refine table_row ht {3} {k,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    push Not at hb
    obtain ⟨hs, hu⟩ := hb
    have hk8 : 8 ≤ k := by
      have : k-1 ≠ 5 := fun he => hs (he ▸ hj)
      omega
    by_cases hi : k-2 ∈ T
    · by_cases hr : 4 ∉ T
      · refine table_row ht {3,4,5} {k+2,k+3} ?_ ?_ hk ?_ ?_
        · simp only [mem_insert, mem_singleton]; grind only
        · simp only [mem_insert, mem_singleton]; grind only
        · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
        · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
      replace hr := not_not.mp hr
      refine table_row ht {3,5} {k,k+2,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    by_cases hr : 4 ∉ T
    · refine table_row ht {3,4,5} {k+1,k+2,k+3} ?_ ?_ hk ?_ ?_
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [mem_insert, mem_singleton]; grind only
      · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
      · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only
    replace hr := not_not.mp hr
    refine table_row ht {3,5,k-2} {k+1,k+2,k+3} ?_ ?_ hk ?_ ?_
    · simp only [mem_insert, mem_singleton]; grind only
    · simp only [mem_insert, mem_singleton]; grind only
    · simp only [lowDeletes, mem_union, mem_insert, mem_singleton]; grind only
    · simp only [OddPay, mem_union, mem_insert, mem_singleton]; grind only

theorem oddTable (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : Finset ℕ → Finset ℕ,
      (∀ T, T ⊆ Finset.Ico 2 k → T ⊆ f T ∧ f T ⊆ Finset.Icc 2 (k+3) ∧ OddPay k (f T)) ∧
      Set.InjOn f {T | T ⊆ Finset.Ico 2 k} := by
  choose! f h using table_exists k hk
  refine ⟨f, fun T ht => ⟨(h T ht).1, (h T ht).2.1, (h T ht).2.2.1⟩, ?_⟩
  intro T ht W hw he
  exact ((h T ht).2.2.2).symm.trans ((congrArg (lowRecover k) he).trans (h W hw).2.2.2)

end

-- For k≥5 all positive differences with D are at most 1. A pair with
-- sum 2k+1 excludes a free source both before and after adjoining 1.
private theorem hard_pay {k : ℕ} (hk : 5 ≤ k) {D E F V : Finset ℕ}
    (hd : ∀ d ∈ D, k+2 ≤ d) (he : ∀ e ∈ E, 2*k+1 ≤ e) (ha : 2*k+1 ∈ E)
    (hv : V ⊆ Finset.Icc 2 (k+3)) (hf : F ⊆ V)
    (hz : ∃ x ∈ V, ∃ y ∈ V, x+y = 2*k+1)
    (hc : ∀ x ∈ V, ∀ y ∈ V, ∀ e ∈ E, e+2 ≤ x+y → x+y-e ∈ V) :
    Pay (2*k+1) (max 1 (k-2)) D E F V := by
  have bound : ∀ x ∈ insert 1 V, 1 ≤ x ∧ x ≤ k+3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · have := Finset.mem_Icc.mp (hv hx)
      omega
  obtain ⟨u, hu, v, hvv, heq⟩ := hz
  have huv : u+v ∈ E := heq.symm ▸ ha
  refine ⟨?_, ⟨?_, Finset.Subset.trans hf (Finset.subset_insert _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (ht | ⟨d, hD, hlt⟩ | ⟨x, hx, hlt⟩)
    · omega
    · have := hd d hD
      omega
    · have := bound x hx
      omega
  · intro x hx
    have := bound x hx
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x hx d hD hlt
    have hb := bound x hx
    have hdd := hd d hD
    exact Finset.mem_insert.mpr (Or.inl (by omega))
  · intro x hx y hy e hee hlt
    have hbx := bound x hx
    have hby := bound y hy
    have hbe := he _ hee
    by_cases low : x+y-e = 1
    · exact Finset.mem_insert.mpr (Or.inl low)
    have hxV : x ∈ V := (Finset.mem_insert.mp hx).resolve_left (by omega)
    have hyV : y ∈ V := (Finset.mem_insert.mp hy).resolve_left (by omega)
    exact Finset.mem_insert_of_mem (hc x hxV y hyV e hee (by omega))
  · intro h1
    have := Finset.mem_Icc.mp (hv h1)
    omega
  · intro H
    exact H.2.2 u hu v hvv huv
  · intro H
    exact H.2 u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hvv) huv

-- The table only asks for 2 in a y-row when x occurs. Similarly 4 is
-- necessary in a z-row only when y occurs. Here a+1 is excluded from E.
private theorem hard_table_pay {k : ℕ} (hk : 5 ≤ k) {D E F V : Finset ℕ}
    (hd : ∀ d ∈ D, k+2 ≤ d) (he : ∀ e ∈ E, 2*k+1 ≤ e)
    (ha : 2*k+1 ∈ E) (hnext : 2*k+2 ∉ E)
    (hv : V ⊆ Finset.Icc 2 (k+3)) (hf : F ⊆ V) (ho : OddPay k V) :
    Pay (2*k+1) (max 1 (k-2)) D E F V := by
  obtain ⟨hz, h3, hx2, hg⟩ := ho
  apply hard_pay hk hd he ha hv hf
  · rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨_, h1, _, h2, by omega⟩
    · exact ⟨_, h1, _, h2, by omega⟩
    · exact ⟨_, h1, _, h2, by omega⟩
  intro x hx y hy e hE hlt
  have hee := he e hE
  have hne : e ≠ 2*k+2 := by rintro rfl; exact hnext hE
  have hbx := Finset.mem_Icc.mp (hv hx)
  have hby := Finset.mem_Icc.mp (hv hy)
  rcases hg with ⟨hnz, _, _⟩ | ⟨_, _, h2, h5, hy4⟩
  · have xn : x ≠ k+3 := by rintro rfl; exact hnz hx
    have yn : y ≠ k+3 := by rintro rfl; exact hnz hy
    have cases : x+y-e = 3 ∨ x+y-e = 2 ∧ (x = k+1 ∨ y = k+1) := by omega
    rcases cases with h | ⟨h, hxy⟩
    · rwa [h]
    · rw [h]
      apply hx2
      rcases hxy with rfl | rfl
      · exact hx
      · exact hy
  · have cases : x+y-e = 2 ∨ x+y-e = 3 ∨ x+y-e = 5 ∨
        x+y-e = 4 ∧ (x = k+2 ∨ y = k+2) := by omega
    rcases cases with h | h | h | ⟨h, hxy⟩
    · rwa [h]
    · rwa [h]
    · rwa [h]
    · rw [h]
      apply hy4
      rcases hxy with rfl | rfl
      · exact hx
      · exact hy

private theorem hard_need {k : ℕ} (hk : 5 ≤ k) {D E F U : Finset ℕ}
    (ha : 2*k+1 ∈ E) (H : Need (2*k+1) (max 1 (k-2)) D E F U) :
    U ⊆ Finset.Icc 2 (k+3) ∧ k+1 ∉ U ∧
    (k+3 ∈ U → k-1 ∉ U) ∧ (k+2 ∈ U → k ∉ U) := by
  obtain ⟨hs, hc, _, h1, _⟩ := H
  have forbid : ∀ x ∈ U, ∀ y ∈ U, x+y = 2*k+2 → False := by
    intro x hx y hy heq
    have h := hc.2.2.2 x hx y hy _ ha (by omega)
    rw [show x+y-(2*k+1) = 1 by omega] at h
    exact h1 h
  refine ⟨?_, fun h => forbid _ h _ h (by omega), ?_, ?_⟩
  · intro x hx
    have hL := Finset.mem_Ico.mp (hc.1 hx)
    have hne : x ≠ 1 := by rintro rfl; exact h1 hx
    have hge : max 1 (k-2) ≤ 2*k+1-x := by
      by_contra! hn
      exact hs (Or.inr (Or.inr ⟨x, hx, hn⟩))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact fun hz hv => forbid _ hz _ hv (by omega)
  · exact fun hy hw => forbid _ hy _ hw (by omega)

-- These three additions distinguish the non-table cases. Neither y nor z
-- changes, so the same position can be read off the output and erased.
private def hard_pick (k : ℕ) (U : Finset ℕ) : ℕ :=
  if k+3 ∈ U then k-2 else if k+2 ∈ U then k-1 else k+1

private theorem hard_non_table {k : ℕ} (hk : 5 ≤ k) {D E F U : Finset ℕ}
    (hd : ∀ d ∈ D, k+2 ≤ d) (he : ∀ e ∈ E, 2*k+1 ≤ e) (ha : 2*k+1 ∈ E)
    (H : Need (2*k+1) (max 1 (k-2)) D E F U) (ht : ¬ U ⊆ Finset.Ico 2 k) :
    let V := insert (hard_pick k U) U
    Pay (2*k+1) (max 1 (k-2)) D E F V ∧ ¬ OddPay k V ∧
      V.erase (hard_pick k V) = U := by
  intro V
  obtain ⟨ub, hx, hzv, hyw⟩ := hard_need hk ha H
  have hmain : k+3 ∈ U ∨ k+2 ∈ U ∨ k ∈ U := by
    by_contra! h
    apply ht
    intro i hi
    have hi0 := Finset.mem_Icc.mp (ub hi)
    have hne : i ≠ k+3 ∧ i ≠ k+2 ∧ i ≠ k+1 ∧ i ≠ k := by
      exact ⟨fun t => h.1 (t ▸ hi), fun t => h.2.1 (t ▸ hi),
        fun t => hx (t ▸ hi), fun t => h.2.2 (t ▸ hi)⟩
    exact Finset.mem_Ico.mpr ⟨hi0.1, by omega⟩
  have hb : 2 ≤ hard_pick k U ∧ hard_pick k U ≤ k+1 := by
    unfold hard_pick
    split
    · omega
    · split <;> omega
  have hit : ∃ i ∈ U, hard_pick k U + i = 2*k+1 := by
    unfold hard_pick
    split
    · rename_i hz
      exact ⟨_, hz, by omega⟩
    · rename_i hnz
      split
      · rename_i hy
        exact ⟨_, hy, by omega⟩
      · rename_i hny
        exact ⟨k, (hmain.resolve_left hnz).resolve_left hny, by omega⟩
  obtain ⟨i, hi, heq⟩ := hit
  have miss : hard_pick k U ∉ U :=
    fun h => H.2.2.1.2 _ h _ hi (by rw [heq]; exact ha)
  have keepZ : k+3 ∈ V ↔ k+3 ∈ U := by
    exact Finset.mem_insert.trans (or_iff_right (by omega))
  have keepY : k+2 ∈ V ↔ k+2 ∈ U := by
    exact Finset.mem_insert.trans (or_iff_right (by omega))
  have keep : hard_pick k V = hard_pick k U := by
    unfold hard_pick
    simp only [keepZ, keepY]
  have bound : ∀ x ∈ V, hard_pick k U + x ≤ 2*k+2 := by
    intro x hxV
    rcases Finset.mem_insert.mp hxV with rfl | hxV
    · omega
    have bx := Finset.mem_Icc.mp (ub hxV)
    unfold hard_pick
    split
    · omega
    · rename_i hnz
      have xz : x ≠ k+3 := fun t => hnz (t ▸ hxV)
      split
      · omega
      · rename_i hny
        have xy : x ≠ k+2 := fun t => hny (t ▸ hxV)
        omega
  refine ⟨?_, ?_, ?_⟩
  · apply hard_pay hk hd he ha
    · intro x hxV
      rcases Finset.mem_insert.mp hxV with rfl | hxV
      · exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
      · exact ub hxV
    · exact Finset.Subset.trans H.2.1.2.1 (Finset.subset_insert _ _)
    · exact ⟨_, Finset.mem_insert_self _ _, _, Finset.mem_insert_of_mem hi, heq⟩
    · intro x hxV y hyV e hE hsum
      have hbase := he _ hE
      have bx := bound _ hxV
      have byy := bound _ hyV
      have hxU : x ∈ U := (Finset.mem_insert.mp hxV).resolve_left (by omega)
      have hyU : y ∈ U := (Finset.mem_insert.mp hyV).resolve_left (by omega)
      exact Finset.mem_insert_of_mem (H.2.1.2.2.2 _ hxU _ hyU _ hE (by omega))
  · intro hp
    rcases hp.2.2.2 with ⟨hnz, hy, h⟩ | ⟨hz, h, _⟩
    · have hnzU := mt keepZ.mpr hnz
      have hyU := keepY.mp hy
      have hw := hyw hyU
      have eq : hard_pick k U = k-1 := by simp [hard_pick, hnzU, hyU]
      rcases h with hwV | hxV
      · exact hw ((Finset.mem_insert.mp hwV).resolve_left (by omega))
      · exact hx ((Finset.mem_insert.mp hxV).resolve_left (by omega))
    · have hzU := keepZ.mp hz
      have hv := hzv hzU
      have eq : hard_pick k U = k-2 := by simp [hard_pick, hzU]
      rcases h with hvV | hxV
      · exact hv ((Finset.mem_insert.mp hvV).resolve_left (by omega))
      · exact hx ((Finset.mem_insert.mp hxV).resolve_left (by omega))
  · rw [keep]
    exact Finset.erase_insert miss

theorem hardLarge (k : ℕ) (hk : 5 ≤ k) : Hard k := by
  intro D E F hd he ha hnext _
  obtain ⟨g, hg, ginj⟩ := oddTable k hk
  let f := fun U : Finset ℕ =>
    if U ⊆ Finset.Ico 2 k then g U else insert (hard_pick k U) U
  have specs (U : Finset ℕ) (H : Need (2*k+1) (max 1 (k-2)) D E F U) :
      Pay (2*k+1) (max 1 (k-2)) D E F (f U) ∧
      (OddPay k (f U) ↔ U ⊆ Finset.Ico 2 k) ∧
      (¬ U ⊆ Finset.Ico 2 k → (f U).erase (hard_pick k (f U)) = U) := by
    by_cases ht : U ⊆ Finset.Ico 2 k
    · obtain ⟨sub, bound, shape⟩ := hg U ht
      rw [show f U = g U by simp [f, ht]]
      exact ⟨hard_table_pay hk hd he ha hnext bound (Finset.Subset.trans H.2.1.2.1 sub)
          shape, iff_of_true shape ht, fun hn => (hn ht).elim⟩
    · obtain ⟨pay, no, inv⟩ := hard_non_table hk hd he ha H ht
      rw [show f U = insert (hard_pick k U) U by simp [f, ht]]
      exact ⟨pay, iff_of_false no ht, fun _ => inv⟩
  refine ⟨f, fun U H => (specs U H).1, ?_⟩
  intro U hU V hV eq
  obtain ⟨_, cU, rU⟩ := specs U hU
  obtain ⟨_, cV, rV⟩ := specs V hV
  have hiff : U ⊆ Finset.Ico 2 k ↔ V ⊆ Finset.Ico 2 k := by rw [← cU, ← cV, eq]
  by_cases ht : U ⊆ Finset.Ico 2 k
  · have htV := hiff.mp ht
    simp only [f, if_pos ht, if_pos htV] at eq
    exact ginj ht htV eq
  · have htV := mt hiff.mpr ht
    exact (rU ht).symm.trans (by rw [eq]; exact rV htV)

theorem count_all : LEcount := by
  apply lecount_of_hard
  intro k hk
  by_cases h : k ≤ 4
  · exact hardTiny k hk h
  · exact hardLarge k (by omega)

end
end Low343

noncomputable section
open scoped Classical
namespace Agg343

def T (A B : Finset ℕ) := ∀ i k l h : ℕ,
  i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A

def Good (n m b : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ x ∈ A, x ≤ n-1-m) ∧ (∀ x ∈ B, x ≤ n-1-b) ∧
  n-1-m ∈ A ∧ n-1-b ∈ B ∧ (0 ∈ A ∨ 0 ∈ B) ∧
  Disjoint A B ∧ T A B ∧ T B A ∧
  (∀ x ∈ A, ∀ y ∈ A, n-1 ≤ x+y → x+y-(n-1) ∈ A)

def profiles (n m b : ℕ) :=
  let M := n-1-m
  let q := n-1-b
  let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
  let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
    i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
  I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
    Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
    (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)

lemma mem_profiles {n m b : ℕ} {A B : Finset ℕ} :
    (A,B) ∈ profiles n m b ↔ Good n m b A B := by
  simp only [profiles,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,
    Finset.subset_iff,Finset.mem_range,Nat.lt_succ_iff,Good,T,and_assoc]

def posF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.1
def negF (n m b : ℕ) := (profiles n m b).filter fun z => 0 ∈ z.2
def L (n : ℕ) := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2 ∧ x.1 < x.2
def center (n : ℕ) := (L n).filter fun x => n = 2*x.1+2
def upper (n : ℕ) := (L n).filter fun x => n < 2*x.1

lemma mem_L {n : ℕ} {x : ℕ × ℕ} :
    x ∈ L n ↔ 1 ≤ x.1 ∧ x.1 ≤ n-2 ∧ 1 ≤ x.2 ∧ x.2 ≤ n-2 ∧ n+1 < x.1+x.2 ∧ x.1 < x.2 := by
  simp only [L,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,and_assoc]

/-- Closure at cut c. A result below the cut is discarded. -/
def Cl (c : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ e ∈ B, x < e → y < e → c+e ≤ x+y → x+y-e ∈ A

def Core (c : ℕ) (A B : Finset ℕ) :=
  Disjoint A B ∧ Cl c A B ∧ Cl c B A

private lemma cutZero {A B : Finset ℕ} (ht : T A B) : Cl 0 A B := by
  intro x hx y hy e he hxe hye hsum
  have h := ht (x+y-e) (e-y) y 0
  rw [show x+y-e+(e-y) = x by omega, show y+(e-y) = e by omega,
    Nat.add_zero, Nat.add_zero] at h
  exact h hx he hy (by omega) (by omega)

theorem good_core {n m b : ℕ} {A B : Finset ℕ} (hx : (m,b) ∈ L n)
    (hg : Good n m b A B) : Core 0 A (insert (n-1) B) := by
  obtain ⟨hm, hmn, _, _, _, _⟩ := mem_L.mp hx
  obtain ⟨ha, _, _, _, _, hd, ht, hu, hadd⟩ := hg
  have hlt : ∀ x ∈ A, x < n-1 := by
    intro x hx'
    have hh := ha x hx'
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx' hy
    rcases Finset.mem_insert.mp hy with e | h
    · have := hlt _ hx'
      omega
    · exact Finset.disjoint_left.mp hd hx' h
  · intro x hX y hY e he hxe hye hs
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hadd _ hX _ hY (by omega)
    · exact cutZero ht _ hX _ hY _ he' hxe hye hs
  · intro x hX y hY e he hxe hye hs
    have hh := hlt _ he
    have xB := (Finset.mem_insert.mp hX).resolve_left (by omega)
    have yB := (Finset.mem_insert.mp hY).resolve_left (by omega)
    exact Finset.mem_insert_of_mem (cutZero hu _ xB _ yB _ he hxe hye hs)

lemma cut_pred_mem {A : Finset ℕ} (hp : ∀ i ∈ A, 1 ≤ i) {x : ℕ} :
    x ∈ A.image Nat.pred ↔ x+1 ∈ A := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
    have := hp i hi
    rw [Nat.pred_eq_sub_one] at e
    rwa [show x+1 = i by omega]
  · intro h
    exact Finset.mem_image.mpr ⟨x+1, h, rfl⟩

private lemma cutOne {A B : Finset ℕ} (ha : ∀ i ∈ A, 1 ≤ i)
    (hb : ∀ i ∈ B, 1 ≤ i) (hc : Cl 1 A B) :
    T (A.image Nat.pred) (B.image Nat.pred) := by
  intro i k l h hik hlk hlh hil hhk
  by_cases ei : i = l
  · exact ei.symm ▸ hlh
  by_cases eh : h = k
  · exact eh.symm ▸ hik
  have hx := (cut_pred_mem ha).mp hik
  have hy := (cut_pred_mem ha).mp hlh
  have he := (cut_pred_mem hb).mp hlk
  have := hc _ hx _ hy _ he (by omega) (by omega) (by omega)
  apply (cut_pred_mem ha).mpr
  rwa [show i+h+1 = i+k+1+(l+h+1)-(l+k+1) by omega]

theorem core_good {n m b : ℕ} {A B : Finset ℕ} (hx : (m,b) ∈ L n)
    (ha : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n-1-m) (hb : ∀ y ∈ B, 1 ≤ y ∧ y ≤ n-1-b)
    (hm : n-1-m ∈ A) (hq : n-1-b ∈ B) (h1 : 1 ∈ A ∨ 1 ∈ B)
    (hc : Core 1 A (insert (n-1) B)) :
    Good (n-1) m b (A.image Nat.pred) (B.image Nat.pred) := by
  obtain ⟨hM, hmn, hB, hbn, _, _⟩ := mem_L.mp hx
  obtain ⟨hd, hA, hE⟩ := hc
  have pa : ∀ i ∈ A, 1 ≤ i := fun i hi => (ha i hi).1
  have pb : ∀ i ∈ B, 1 ≤ i := fun i hi => (hb i hi).1
  have clA : Cl 1 A B := by
    intro x xi y yi e ei
    exact hA _ xi _ yi e (Finset.mem_insert_of_mem ei)
  have clB : Cl 1 B A := by
    intro x xi y yi e ei hxe hye hsum
    have hh := hE x (Finset.mem_insert_of_mem xi)
      y (Finset.mem_insert_of_mem yi) _ ei hxe hye hsum
    have := ha _ ei
    exact (Finset.mem_insert.mp hh).resolve_left (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cutOne pa pb clA, cutOne pb pa clB, ?_⟩
  · intro x hx'
    have := ha _ ((cut_pred_mem pa).mp hx')
    omega
  · intro y hy'
    have := hb _ ((cut_pred_mem pb).mp hy')
    omega
  · rw [cut_pred_mem pa, show n-1-1-m+1 = n-1-m by omega]
    exact hm
  · rw [cut_pred_mem pb, show n-1-1-b+1 = n-1-b by omega]
    exact hq
  · rw [cut_pred_mem pa, cut_pred_mem pb]
    exact h1
  · apply Finset.disjoint_left.mpr
    intro x hx' hy'
    exact Finset.disjoint_left.mp hd ((cut_pred_mem pa).mp hx')
      (Finset.mem_insert_of_mem ((cut_pred_mem pb).mp hy'))
  · intro x hx' y hy' hxy
    have hi := (cut_pred_mem pa).mp hx'
    have hj := (cut_pred_mem pa).mp hy'
    have ei := ha _ hi
    have ej := ha _ hj
    have hh := hA _ hi _ hj (n-1) (Finset.mem_insert_self _ _)
      (by omega) (by omega) (by omega)
    apply (cut_pred_mem pa).mpr
    rwa [show x+y-(n-1-1)+1 = x+1+(y+1)-(n-1) by omega]
def Common (a : ℕ) (D E F U : Finset ℕ) : Prop :=
  U ⊆ Finset.Ico 1 a ∧ F ⊆ U ∧
  (∀ u ∈ U, ∀ d ∈ D, d < u → u-d ∈ U) ∧
  (∀ u ∈ U, ∀ v ∈ U, ∀ e ∈ E, e < u+v → u+v-e ∈ U)

def Free (D E U : Finset ℕ) : Prop :=
  Disjoint U D ∧ (∀ u ∈ U, ∀ v ∈ U, u+v ∉ E)

/-- Once the two upper sets have been fixed, the lower set only sees
    positive shifts, ternary sums and the values forced from above. -/
theorem fiber_data (a : ℕ) (A H : Finset ℕ)
    (ha : a ∈ A) (hA : ∀ x ∈ A, a ≤ x) (hh : ∀ x ∈ H, a ≤ x) :
    ∃ D F : Finset ℕ, (∀ d ∈ D, 1 ≤ d) ∧
      ∀ U : Finset ℕ, U ⊆ Finset.Ico 1 a → Core 0 (insert 0 A) (H ∪ U) →
        (Common a D A F U ∧ Free D A U) ∧
        (∀ V : Finset ℕ, Common a D A F V → Core 1 A (H ∪ V)) := by
  let D := ((insert a A ×ˢ H).image (fun z => z.1 - z.2)).erase 0
  let F := (Finset.Ico 1 a).filter fun z =>
    ∃ x ∈ H, ∃ y ∈ H, ∃ e ∈ A, x < e ∧ y < e ∧ z = x+y-e
  have hD : ∀ d : ℕ, d ∈ D ↔ ∃ e ∈ A, ∃ h ∈ H, h < e ∧ d = e-h := by
    intro d
    simp only [D, Finset.insert_eq_of_mem ha, Finset.mem_erase, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hz, ⟨e,h⟩, ⟨he,hh'⟩, hd⟩
      dsimp at hd
      exact ⟨e, he, h, hh', by omega, hd.symm⟩
    · rintro ⟨e,he,h,hh',hlt,rfl⟩
      exact ⟨by omega, (e,h), ⟨he,hh'⟩, rfl⟩
  refine ⟨D, F, ?_, ?_⟩
  · intro d hd
    obtain ⟨e,_,h,_,_,rfl⟩ := (hD d).mp hd
    omega
  intro U hu hc
  obtain ⟨hd, hcl, hcr⟩ := hc
  have hu' : ∀ x ∈ U, 1 ≤ x ∧ x < a := fun _ hx => Finset.mem_Ico.mp (hu hx)
  have h0 : 0 ∉ H ∪ U := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
  have low : ∀ x ∈ H ∪ U, x < a → x ∈ U := by
    intro x hx hxa
    rcases Finset.mem_union.mp hx with h | h
    · exact False.elim ((Nat.not_le_of_lt hxa) (hh _ h))
    · exact h
  constructor
  · refine ⟨⟨hu, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz', x,hx,y,hy,e,he,hxe,hye,rfl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hpos,hlt⟩ := Finset.mem_Ico.mp hz'
      apply low _ _ hlt
      exact hcr x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
        e (Finset.mem_insert_of_mem he) hxe hye (by omega)
    · intro u huu d hdd hdu
      obtain ⟨e,he,h,hH,hhe,rfl⟩ := (hD d).mp hdd
      have h₁ := hu' _ huu
      have h₂ := hA _ he
      have h₃ := hcr u (Finset.mem_union_right _ huu)
        h (Finset.mem_union_left _ hH) e (Finset.mem_insert_of_mem he)
        (by omega) hhe (by omega)
      rw [show u-(e-h) = u+h-e by omega]
      exact low _ h₃ (by omega)
    · intro u huu v hvv e he heuv
      have h₁ := hu' _ huu
      have h₂ := hu' _ hvv
      have h₃ := hA _ he
      apply low _ _ (by omega)
      exact hcr u (Finset.mem_union_right _ huu) v (Finset.mem_union_right _ hvv)
        e (Finset.mem_insert_of_mem he) (by omega) (by omega) (by omega)
    · apply Finset.disjoint_left.mpr
      intro u huu hud
      obtain ⟨e,he,h,hH,hhe,heq⟩ := (hD u).mp hud
      have h₁ := hu' _ huu
      have h₂ := hA _ he
      have h₃ := hcr u (Finset.mem_union_right _ huu)
        h (Finset.mem_union_left _ hH) e (Finset.mem_insert_of_mem he)
        (by omega) hhe (by omega)
      rw [show u+h-e = 0 by omega] at h₃
      exact h0 h₃
    · intro u huu v hvv he
      have h₁ := hu' _ huu
      have h₂ := hu' _ hvv
      have h₃ := hcr u (Finset.mem_union_right _ huu)
        v (Finset.mem_union_right _ hvv) (u+v) (Finset.mem_insert_of_mem he)
        (by omega) (by omega) (by omega)
      rw [Nat.sub_self] at h₃
      exact h0 h₃
  intro V hv
  obtain ⟨hv₁,hvF,hvD,hvE⟩ := hv
  have hv' : ∀ x ∈ V, 1 ≤ x ∧ x < a := fun _ hx => Finset.mem_Ico.mp (hv₁ hx)
  have shift : ∀ x ∈ V, ∀ y ∈ H, ∀ e ∈ A, y < e → e < x+y → x+y-e ∈ V := by
    intro x hx y hy e he hye hsum
    have hd' := (hD (e-y)).mpr ⟨e,he,y,hy,hye,rfl⟩
    rw [show x+y-e = x-(e-y) by omega]
    exact hvD x hx (e-y) hd' (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    rcases Finset.mem_union.mp hx' with h | h
    · exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hx)
        (Finset.mem_union_left _ h)
    · exact (Nat.not_le_of_lt (hv' x h).2) (hA x hx)
  · intro x hx y hy e he hxe hye hsum
    rcases Finset.mem_union.mp he with he' | he'
    · have ht := hcl x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        e (Finset.mem_union_left _ he') hxe hye (by omega)
      exact (Finset.mem_insert.mp ht).resolve_left (by omega)
    · have := hA _ hx
      have := hv' _ he'
      omega
  · intro x hx y hy e he hxe hye hsum
    rcases Finset.mem_union.mp hx with hx' | hx' <;>
      rcases Finset.mem_union.mp hy with hy' | hy'
    · by_cases hlt : x+y-e < a
      · apply Finset.mem_union_right
        apply hvF
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hlt⟩,
          x,hx',y,hy',e,he,hxe,hye,rfl⟩
      · have ht := hcr x (Finset.mem_union_left _ hx') y (Finset.mem_union_left _ hy')
          e (Finset.mem_insert_of_mem he) hxe hye (by omega)
        rcases Finset.mem_union.mp ht with hh' | hu''
        · exact Finset.mem_union_left _ hh'
        · exact False.elim (hlt (hu' _ hu'').2)
    · apply Finset.mem_union_right
      rw [Nat.add_comm x y]
      exact shift y hy' x hx' e he hxe (by omega)
    · exact Finset.mem_union_right _ (shift x hx' y hy' e he hye (by omega))
    · exact Finset.mem_union_right _ (hvE x hx' y hy' e he (by omega))

def LEcount : Prop :=
  ∀ (a : ℕ) (D E F : Finset ℕ), 2 ≤ a → (∀ d ∈ D, 1 ≤ d) →
    (∀ e ∈ E, a ≤ e) → a ∈ E →
    let w := (Finset.Ico 1 a).powerset
    (w.filter fun U => Common a D E F U ∧ Free D E U).card ≤
      (w.filter fun U => Common a D E F U ∧ 1 ∈ U).card

private lemma regular_embedding (S T : Finset (Finset ℕ)) (h : S.card ≤ T.card) :
    ∃ g : Finset ℕ → Finset ℕ, (∀ U ∈ S, g U ∈ T) ∧
      ∀ U V, U ∈ S → V ∈ S → g U = g V → U = V := by
  have hc : Fintype.card ↥S ≤ Fintype.card ↥T := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let g := fun U : Finset ℕ => if h : U ∈ S then (e ⟨U,h⟩).val else ∅
  have he : ∀ U, ∀ h : U ∈ S, g U = (e ⟨U,h⟩).val := by
    intro U hu
    exact dif_pos hu
  refine ⟨g, ?_, ?_⟩
  · intro U hu
    rw [he U hu]
    exact (e ⟨U,hu⟩).property
  · intro U V hu hv hUV
    rw [he U hu, he V hv] at hUV
    exact congrArg Subtype.val (e.injective (Subtype.ext hUV))

/-- Work over one fixed upper set.  For a = 1 the endpoint is
    already present, so we may take the identity on the lower sets. -/
private theorem regular_fiber (le : LEcount) (A : Finset ℕ) (a : ℕ)
    (ha : a ∈ A) (hA : ∀ x ∈ A, a ≤ x) (ha1 : 1 ≤ a)
    (H : Finset ℕ) (hh : ∀ x ∈ H, a ≤ x) :
    ∃ g : Finset ℕ → Finset ℕ,
      (∀ U, (U ⊆ Finset.Ico 1 a ∧ Core 0 (insert 0 A) (H ∪ U)) →
        g U ⊆ Finset.Ico 1 a ∧ Core 1 A (H ∪ g U) ∧ (1 ∈ A ∨ 1 ∈ g U)) ∧
      ∀ U V, (U ⊆ Finset.Ico 1 a ∧ Core 0 (insert 0 A) (H ∪ U)) →
        (V ⊆ Finset.Ico 1 a ∧ Core 0 (insert 0 A) (H ∪ V)) →
        g U = g V → U = V := by
  obtain ⟨D,F,hD,h⟩ := fiber_data a A H ha hA hh
  by_cases ha' : a = 1
  · refine ⟨id, ?_, fun _ _ _ _ he => he⟩
    intro U hu
    have hd := h U hu.1 hu.2
    exact ⟨hu.1, hd.2 U hd.1.1, Or.inl (ha' ▸ ha)⟩
  let w := (Finset.Ico 1 a).powerset
  let s := w.filter fun U => Common a D A F U ∧ Free D A U
  let t := w.filter fun U => Common a D A F U ∧ 1 ∈ U
  obtain ⟨g,hg,hi⟩ := regular_embedding s t (le a D A F (by omega) hD hA ha)
  have hs : ∀ U, (U ⊆ Finset.Ico 1 a ∧ Core 0 (insert 0 A) (H ∪ U)) → U ∈ s := by
    intro U hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1, (h U hu.1 hu.2).1⟩
  refine ⟨g, ?_, fun U V hu hv => hi U V (hs U hu) (hs V hv)⟩
  intro U hu
  have ht := (Finset.mem_filter.mp (hg U (hs U hu))).2
  exact ⟨ht.1.1, (h U hu.1 hu.2).2 _ ht.1, Or.inr ht.2⟩

theorem lift_regular (le : LEcount) (A : Finset ℕ) (a : ℕ)
    (ha : a ∈ A) (hA : ∀ x ∈ A, a ≤ x) (ha1 : 1 ≤ a) :
    ∃ f : Finset ℕ → Finset ℕ,
      (∀ B, Core 0 (insert 0 A) B →
        Core 1 A (f B) ∧ (1 ∈ A ∨ 1 ∈ f B) ∧ 0 ∉ f B ∧
        (∀ t ≥ a, t ∈ f B ↔ t ∈ B)) ∧
      ∀ B C, Core 0 (insert 0 A) B → Core 0 (insert 0 A) C →
        f B = f C → B = C := by
  let High := {H : Finset ℕ // ∀ x ∈ H, a ≤ x}
  let high : Finset ℕ → High := fun B =>
    ⟨B.filter (fun x => a ≤ x), fun _ hx => (Finset.mem_filter.mp hx).2⟩
  let low := fun B : Finset ℕ => B.filter fun x => x < a
  choose g hg hi using fun H : High =>
    regular_fiber le A a ha hA ha1 H.val H.property
  let f := fun B => (high B).val ∪ g (high B) (low B)
  have split : ∀ B, (high B).val ∪ low B = B := by
    intro B
    ext x
    simp only [high, low, Finset.mem_union, Finset.mem_filter]
    by_cases e : x < a
    · simp [e]
    · simp [e, Nat.le_of_not_gt e]
  have valid : ∀ B, Core 0 (insert 0 A) B →
      low B ⊆ Finset.Ico 1 a ∧ Core 0 (insert 0 A) ((high B).val ∪ low B) := by
    intro B h
    rw [split B]
    refine ⟨?_,h⟩
    intro x hx
    obtain ⟨hxb,hxl⟩ := Finset.mem_filter.mp hx
    have hz : x ≠ 0 := by
      intro e
      exact Finset.disjoint_left.mp h.1 (Finset.mem_insert_self _ _) (e ▸ hxb)
    exact Finset.mem_Ico.mpr ⟨by omega,hxl⟩
  have decode : ∀ B, Core 0 (insert 0 A) B →
      high (f B) = high B ∧ low (f B) = g (high B) (low B) := by
    intro B h
    have hsub := (hg (high B) (low B) (valid B h)).1
    constructor
    · apply Subtype.ext
      ext x
      simp only [high, f, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hh | hh,hx⟩
        · exact hh
        · have hl := (Finset.mem_Ico.mp (hsub hh)).2
          omega
      · exact fun hx => ⟨Or.inl hx,hx.2⟩
    · ext x
      simp only [low, f, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hh | hh,hx⟩
        · exact False.elim ((Nat.not_le_of_gt hx) ((high B).property _ hh))
        · exact hh
      · exact fun hh => ⟨Or.inr hh,(Finset.mem_Ico.mp (hsub hh)).2⟩
  refine ⟨f, ?_, ?_⟩
  · intro B h
    obtain ⟨hs,hcore,h1⟩ := hg (high B) (low B) (valid B h)
    refine ⟨hcore, h1.imp_right (fun h' => Finset.mem_union_right _ h'), ?_, ?_⟩
    · intro hz
      rcases Finset.mem_union.mp hz with hz' | hz'
      · have := (high B).property _ hz'
        omega
      · have := (Finset.mem_Ico.mp (hs hz')).1
        omega
    · intro t ht
      have he := congrArg Subtype.val (decode B h).1
      have em : t ∈ (high (f B)).val ↔ t ∈ (high B).val := by rw [he]
      simpa only [high, Finset.mem_filter, ht, and_true] using em
  · intro B C hb hc he
    have e₁ : high B = high C := by rw [← (decode B hb).1, he, (decode C hc).1]
    have e₂ : g (high B) (low B) = g (high C) (low C) := by
      rw [← (decode B hb).2, he, (decode C hc).2]
    have cv := valid C hc
    rw [← e₁] at e₂ cv
    have el := hi (high B) (low B) (low C) (valid B hb) cv e₂
    calc
      B = (high B).val ∪ low B := (split B).symm
      _ = (high C).val ∪ low C := by rw [e₁,el]
      _ = C := split C

-- For q < a < 2q, the distance a-q is smaller than q. Inserting it or 1
-- does not change the maximum. Neither can force a positive new difference.
theorem lift_mid (A : Finset ℕ) (a q N : ℕ) (ha : a ∈ A) (hA : ∀ x ∈ A, a ≤ x)
    (hs : q < a) (hl : a < 2*q) (hn : ∀ t ∈ A, t < N) :
    ∃ f : Finset ℕ → Finset ℕ, (∀ B : Finset ℕ, q ∈ B → (∀ x ∈ B, x ≤ q) →
      Core 0 (insert 0 A) (insert N B) →
      Core 1 A (insert N (f B)) ∧ 1 ∈ f B ∧ 0 ∉ f B ∧ q ∈ f B ∧ (∀ x ∈ f B, x ≤ q)) ∧
      ∀ B C : Finset ℕ, q ∈ B → q ∈ C → (∀ x ∈ B, x ≤ q) → (∀ x ∈ C, x ≤ q) →
        Core 0 (insert 0 A) (insert N B) → Core 0 (insert 0 A) (insert N C) →
        f B = f C → B = C := by
  let d := a-q
  have hd : 1 ≤ d ∧ d < q ∧ d+q = a := by unfold d; omega
  let pick (B : Finset ℕ) := if 1 ∈ B then d else 1
  let f (B : Finset ℕ) := insert (pick B) B
  have pick_bound (B : Finset ℕ) : 1 ≤ pick B ∧ pick B ≤ d := by
    unfold pick
    split <;> omega
  have missing (B : Finset ℕ) (hq : q ∈ B)
      (hc : Core 0 (insert 0 A) (insert N B)) : d ∉ B := by
    intro hb
    have hz := hc.2.2 d (Finset.mem_insert_of_mem hb) q (Finset.mem_insert_of_mem hq)
      a (Finset.mem_insert_of_mem ha) (by omega) hs (by omega)
    rw [show d+q-a = 0 by omega] at hz
    exact Finset.disjoint_left.mp hc.1 (Finset.mem_insert_self _ _) hz
  let undo (V : Finset ℕ) := V.erase (if d ∈ V then d else 1)
  have recover (B : Finset ℕ) (hq : q ∈ B)
      (hc : Core 0 (insert 0 A) (insert N B)) : undo (f B) = B := by
    have hmiss := missing B hq hc
    have hp : (if d ∈ f B then d else 1) = pick B := by
      by_cases h1 : 1 ∈ B
      · simp [f, pick, h1]
      · by_cases hde : d = 1
        · simp [f, pick, h1, hde]
        · simp [f, pick, h1, hde, hmiss]
    unfold undo
    rw [hp]
    apply Finset.erase_insert
    unfold pick
    split
    · exact hmiss
    · assumption
  refine ⟨f, ?_, ?_⟩
  · intro B hq hB hc
    have hp := pick_bound B
    have hmax : ∀ x ∈ f B, x ≤ q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact hB _ hx
    have hz : 0 ∉ f B := by
      intro h0
      rcases Finset.mem_insert.mp h0 with he | h0
      · omega
      · exact Finset.disjoint_left.mp hc.1 (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem h0)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, hz, Finset.mem_insert_of_mem hq, hmax⟩
    · apply Finset.disjoint_left.mpr
      intro x hx he
      have hxN := hn _ hx
      have hax := hA _ hx
      rcases Finset.mem_insert.mp he with he | he
      · omega
      · have := hmax _ he
        omega
    · intro x hx y hy e he hxe hye hsum
      rcases Finset.mem_insert.mp he with heq | he
      · subst e
        have ht := hc.2.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
          N (Finset.mem_insert_self _ _) hxe hye (by omega)
        exact (Finset.mem_insert.mp ht).resolve_left (by omega)
      · have hax := hA _ hx
        have hmaxe := hmax _ he
        omega
    · intro x hx y hy e he hxe hye hsum
      have heN := hn _ he
      have hae := hA _ he
      have hxF : x ∈ f B := (Finset.mem_insert.mp hx).resolve_left (by omega)
      have hyF : y ∈ f B := (Finset.mem_insert.mp hy).resolve_left (by omega)
      have hxq := hmax _ hxF
      have hyq := hmax _ hyF
      have hxB : x ∈ B := (Finset.mem_insert.mp hxF).resolve_left (by omega)
      have hyB : y ∈ B := (Finset.mem_insert.mp hyF).resolve_left (by omega)
      have ht := hc.2.2 x (Finset.mem_insert_of_mem hxB) y (Finset.mem_insert_of_mem hyB)
        e (Finset.mem_insert_of_mem he) hxe hye (by omega)
      rcases Finset.mem_insert.mp ht with hN | ht
      · exact Finset.mem_insert.mpr (Or.inl hN)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    · by_cases h1 : 1 ∈ B <;> simp [f, pick, h1]
  · intro B C hqB hqC _ _ hcB hcC eq
    exact (recover B hqB hcB).symm.trans ((congrArg undo eq).trans (recover C hqC hcC))

/-- Fixing the positive labels, keep all labels above the lower cut,
    in particular the virtual negative label N. -/
private lemma posLift (le : LEcount) (A : Finset ℕ) (a q N : ℕ)
    (ha : a ∈ A) (hA : ∀ x ∈ A, a ≤ x)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2*q) (hqN : q < N)
    (hN : ∀ t ∈ A, t < N) :
    ∃ f : Finset ℕ → Finset ℕ,
      (∀ B : Finset ℕ, q ∈ B → (∀ x ∈ B, x ≤ q) →
        Core 0 (insert 0 A) (insert N B) →
        Core 1 A (insert N (f B)) ∧ (1 ∈ A ∨ 1 ∈ f B) ∧
          0 ∉ f B ∧ q ∈ f B ∧ (∀ x ∈ f B, x ≤ q)) ∧
      ∀ B C : Finset ℕ, q ∈ B → q ∈ C → (∀ x ∈ B, x ≤ q) → (∀ x ∈ C, x ≤ q) →
        Core 0 (insert 0 A) (insert N B) → Core 0 (insert 0 A) (insert N C) →
        f B = f C → B = C := by
  by_cases hreg : a ≤ q
  · obtain ⟨g,hg,hi⟩ := lift_regular le A a ha hA ha1
    let f := fun B : Finset ℕ => (g (insert N B)).erase N
    have keep : ∀ B : Finset ℕ, Core 0 (insert 0 A) (insert N B) →
        insert N (f B) = g (insert N B) := by
      intro B hc
      apply Finset.insert_erase
      exact ((hg _ hc).2.2.2 N (by omega)).mpr (Finset.mem_insert_self _ _)
    refine ⟨f, ?_, ?_⟩
    · intro B hq hb hc
      obtain ⟨hu,h1,hz,hup⟩ := hg _ hc
      refine ⟨(keep B hc).symm ▸ hu, ?_, ?_, ?_, ?_⟩
      · exact h1.imp_right fun h => Finset.mem_erase.mpr ⟨by omega,h⟩
      · intro h0
        exact hz (Finset.mem_erase.mp h0).2
      · exact Finset.mem_erase.mpr ⟨by omega,
          (hup q hreg).mpr (Finset.mem_insert_of_mem hq)⟩
      · intro x hx
        by_contra! e
        obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
        have hxb := (Finset.mem_insert.mp ((hup x (by omega)).mp hx')).resolve_left hne
        exact (Nat.not_le_of_gt e) (hb x hxb)
    · intro B C _ _ hb hc hbc hcc e
      have eg : g (insert N B) = g (insert N C) := by
        rw [← keep B hbc, ← keep C hcc,e]
      have e' := hi _ _ hbc hcc eg
      have nb : N ∉ B := fun h => (Nat.not_le_of_gt hqN) (hb _ h)
      have nc : N ∉ C := fun h => (Nat.not_le_of_gt hqN) (hc _ h)
      simpa only [Finset.erase_insert nb, Finset.erase_insert nc] using
        congrArg (fun U : Finset ℕ => U.erase N) e'
  rcases lt_or_eq_of_le ha2 with hmid | heq
  · obtain ⟨g,hg,hi⟩ := lift_mid A a q N ha hA (by omega) hmid hN
    refine ⟨g, ?_, hi⟩
    intro B hq hb hc
    obtain ⟨hu,h1,rest⟩ := hg B hq hb hc
    exact ⟨hu,Or.inr h1,rest⟩
  · have empty : ∀ B : Finset ℕ, q ∈ B →
        Core 0 (insert 0 A) (insert N B) → False := by
      intro B hq hc
      have hq' : q ∈ insert N B := Finset.mem_insert_of_mem hq
      have hz := hc.2.2 q hq' q hq' a (Finset.mem_insert_of_mem ha)
        (by omega) (by omega) (by omega)
      rw [show q+q-a = 0 by omega] at hz
      exact Finset.disjoint_left.mp hc.1 (Finset.mem_insert_self _ _) hz
    exact ⟨id, fun B hq _ hc => (empty B hq hc).elim, fun _ _ _ _ _ _ _ _ e => e⟩

private lemma posPred_cancel {S T : Finset ℕ} (hS : 0 ∉ S) (hT : 0 ∉ T)
    (h : S.image Nat.pred = T.image Nat.pred) : S = T := by
  have ps : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    by_contra! he
    exact hS ((show x = 0 by omega) ▸ hx)
  have pt : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    by_contra! he
    exact hT ((show x = 0 by omega) ▸ hx)
  ext x
  cases x with
  | zero => simp [hS,hT]
  | succ x => rw [← cut_pred_mem ps, h, cut_pred_mem pt]

theorem pos_fixed (le : LEcount) (n m b : ℕ) (hx : (m,b) ∈ L n)
    (hn : 2*m < n) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A)
    (hA : ∀ x ∈ A, a ≤ x) (ha1 : 1 ≤ a) (ha2 : a ≤ 2*(n-1-b)) :
    let Bs := (Finset.range n).powerset
    (Bs.filter fun B => Good n m b (insert 0 A) B).card ≤
      (Bs.filter fun B => Good (n-1) m b (A.image Nat.pred) B).card := by
  intro Bs
  by_cases hex : ∃ B : Finset ℕ, Good n m b (insert 0 A) B
  · obtain ⟨B₀,hg₀⟩ := hex
    obtain ⟨hm,hmn,hb,hbn,hs,hmb⟩ := mem_L.mp hx
    have hh : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n-1-m := by
      intro x h
      exact ⟨le_trans ha1 (hA x h), hg₀.1 x (Finset.mem_insert_of_mem h)⟩
    have ham : n-1-m ∈ A := (Finset.mem_insert.mp hg₀.2.2.1).resolve_left (by omega)
    have hN : ∀ t ∈ A, t < n-1 := by
      intro t ht
      have := hh t ht
      omega
    obtain ⟨f,hf,hi⟩ := posLift le A a (n-1-b) (n-1) ha hA ha1 ha2 (by omega) hN
    have ready : ∀ B : Finset ℕ, Good n m b (insert 0 A) B →
        Core 1 A (insert (n-1) (f B)) ∧ (1 ∈ A ∨ 1 ∈ f B) ∧ 0 ∉ f B ∧
          n-1-b ∈ f B ∧ (∀ x ∈ f B, x ≤ n-1-b) :=
      fun B h => hf B h.2.2.2.1 h.2.1 (good_core hx h)
    apply Finset.card_le_card_of_injOn (fun B : Finset ℕ => (f B).image Nat.pred)
    · intro B hB
      have h := (Finset.mem_filter.mp hB).2
      obtain ⟨hc,h1,hz,hq,hbound⟩ := ready B h
      have hb' : ∀ x ∈ f B, 1 ≤ x ∧ x ≤ n-1-b := by
        intro x hx'
        have hu : x ≠ 0 := by intro e; exact hz (e ▸ hx')
        exact ⟨by omega,hbound x hx'⟩
      have dest := core_good hx hh hb' ham hq h1 hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, dest⟩
      intro x hx'
      have := dest.2.1 x hx'
      exact Finset.mem_range.mpr (by omega)
    · intro B hB C hC he
      have h := (Finset.mem_filter.mp hB).2
      have j := (Finset.mem_filter.mp hC).2
      exact hi B C h.2.2.2.1 j.2.2.2.1 h.2.1 j.2.1
        (good_core hx h) (good_core hx j)
        (posPred_cancel (ready B h).2.2.1 (ready C j).2.2.1 he)
  · have hempty : (Bs.filter fun B => Good n m b (insert 0 A) B) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      exact hex ⟨B,(Finset.mem_filter.mp hB).2⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

def decor (q : ℕ) (H : Finset ℕ) (x y : Bool) : Finset ℕ :=
  H ∪ (if x then {2*q-1} else ∅) ∪ (if y then {2*q-2} else ∅)

lemma mem_decor {q t : ℕ} {H : Finset ℕ} {x y : Bool} :
    t ∈ decor q H x y ↔ t ∈ H ∨ (x = true ∧ t = 2*q-1) ∨ (y = true ∧ t = 2*q-2) := by
  cases x <;> cases y <;> simp [decor] <;> tauto

def ExSrc (q : ℕ) (x y : Bool) (E : Finset ℕ) : Prop :=
  2 ≤ q ∧ (∀ t ∈ E, 1 ≤ t ∧ t ≤ q) ∧ q ∈ E ∧
    (x = true → 3 ≤ q ∧ 1 ∈ E ∧ q-1 ∉ E) ∧
    (y = true → 5 ≤ q ∧ 2 ∈ E ∧ q-1 ∉ E ∧ q-2 ∉ E)

def ExDst (q : ℕ) (_x y : Bool) (E : Finset ℕ) : Prop :=
  2 ≤ q ∧ (∀ t ∈ E, 1 ≤ t ∧ t ≤ q) ∧ q ∈ E ∧
    1 ∈ E ∧ (y = true → 3 ≤ q ∧ 2 ∈ E)

/-- Each optional positive label forces the corresponding difference
    in E, but no pair of elements of E can add up to that label. -/
theorem ex_src {n m b q : ℕ} {H E : Finset ℕ} {x y : Bool}
    (hx : (m,b) ∈ L n) (he : q = n-1-b) (hq : 2 ≤ q)
    (hy : q = 2 → y = false)
    (hg : Good n m b (insert 0 (decor q H x y)) E) : ExSrc q x y E := by
  have hcl := (good_core hx hg).2.2
  obtain ⟨hm,hmn,hb,hbn,hs,hmb⟩ := mem_L.mp hx
  obtain ⟨_,hE,_,hqe,_,hd,_,_,_⟩ := hg
  rw [← he] at hE hqe
  have hz : 0 ∉ E := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
  have hrel : ∀ z ∈ decor q H x y, q < z →
      ∀ u ∈ E, ∀ v ∈ E, z ≤ u+v → u+v-z ∈ E := by
    intro z hz' hqz u hu v hv hsum
    have huq := hE _ hu
    have hvq := hE _ hv
    have ht := hcl u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      z (Finset.mem_insert_of_mem hz') (by omega) (by omega) (by omega)
    exact (Finset.mem_insert.mp ht).resolve_left (by omega)
  refine ⟨hq,?_,hqe,?_,?_⟩
  · intro t ht
    have hpos : t ≠ 0 := by rintro rfl; exact hz ht
    exact ⟨by omega,hE t ht⟩
  · intro hxt
    have hu := hrel (2*q-1) (mem_decor.mpr (Or.inr (Or.inl ⟨hxt,rfl⟩))) (by omega)
    have h1 := hu q hqe q hqe (by omega)
    rw [show q+q-(2*q-1) = 1 by omega] at h1
    have hmiss : q-1 ∉ E := by
      intro hh
      have hbad := hu q hqe (q-1) hh (by omega)
      rw [show q+(q-1)-(2*q-1) = 0 by omega] at hbad
      exact hz hbad
    have hne : q-1 ≠ 1 := by intro h; exact hmiss (h.symm ▸ h1)
    exact ⟨by omega,h1,hmiss⟩
  · intro hyt
    have h3 : 3 ≤ q := by
      by_contra! h
      have := hy (by omega)
      simp_all
    have hu := hrel (2*q-2) (mem_decor.mpr (Or.inr (Or.inr ⟨hyt,rfl⟩))) (by omega)
    have h2 := hu q hqe q hqe (by omega)
    rw [show q+q-(2*q-2) = 2 by omega] at h2
    have hm1 : q-1 ∉ E := by
      intro hh
      have hbad := hu (q-1) hh (q-1) hh (by omega)
      rw [show q-1+(q-1)-(2*q-2) = 0 by omega] at hbad
      exact hz hbad
    have hm2 : q-2 ∉ E := by
      intro hh
      have hbad := hu q hqe (q-2) hh (by omega)
      rw [show q+(q-2)-(2*q-2) = 0 by omega] at hbad
      exact hz hbad
    have hne1 : q-1 ≠ 2 := by intro h; exact hm1 (h.symm ▸ h2)
    have hne2 : q-2 ≠ 2 := by intro h; exact hm2 (h.symm ▸ h2)
    exact ⟨by omega,h2,hm1,hm2⟩

lemma ex_high {n m b q : ℕ} {H : Finset ℕ}
    (hx : (m,b) ∈ L n) (hn : 2*m < n) (hH : ∀ t ∈ H, 2*q < t)
    (h0 : ∃ W, Good n m b (insert 0 H) W) :
    2*q < m ∧ n-1-m ∈ H := by
  obtain ⟨hm,_,_,_,_,_⟩ := mem_L.mp hx
  obtain ⟨W,_,_,hM,_,_,_,_,_,hadd⟩ := h0
  have hM' := (Finset.mem_insert.mp hM).resolve_left (by omega)
  refine ⟨?_,hM'⟩
  by_contra! hmq
  let t := H.min' ⟨_,hM'⟩
  have ht : t ∈ H := H.min'_mem _
  have he := hH t ht
  have hf := hadd t (Finset.mem_insert_of_mem ht) _ hM (by omega)
  have hl := (Finset.mem_insert.mp hf).resolve_left (by omega)
  have hle : t ≤ t+(n-1-m)-(n-1) := Finset.min'_le H _ hl
  omega

theorem ex_dst {n m b q : ℕ} {H E : Finset ℕ} {x y : Bool}
    (hx : (m,b) ∈ L n) (hn : 2*m < n) (he : q = n-1-b)
    (hH : ∀ t ∈ H, 2*q < t) (h0 : ∃ W, Good n m b (insert 0 H) W)
    (hd : ExDst q x y E) :
    Good (n-1) m b ((decor q H x y).image Nat.pred) (E.image Nat.pred) := by
  obtain ⟨hmq,hM⟩ := ex_high hx hn hH h0
  obtain ⟨W,hG⟩ := h0
  obtain ⟨hm,hmn,hb,hbn,_,_⟩ := mem_L.mp hx
  obtain ⟨hq,hE,hqe,h1,hy⟩ := hd
  have htop := hH _ hM
  have bound : ∀ t ∈ decor q H x y, q < t ∧ t ≤ n-1-m := by
    intro t ht
    rcases mem_decor.mp ht with h | ⟨_,rfl⟩ | ⟨hyt,rfl⟩
    · have := hH _ h
      exact ⟨by omega,hG.1 t (Finset.mem_insert_of_mem h)⟩
    · omega
    · have := (hy hyt).1
      omega
  have big : ∀ t ∈ decor q H x y, m < t → t ∈ H := by
    intro t ht hmt
    rcases mem_decor.mp ht with h | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact h
    · omega
    · omega
  have ah : ∀ t ∈ decor q H x y, 1 ≤ t ∧ t ≤ n-1-m := by
    intro t ht
    have := bound _ ht
    omega
  rw [he] at hE hqe
  apply core_good hx ah hE (mem_decor.mpr (Or.inl hM)) hqe (Or.inr h1)
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t ht he'
    have := bound _ ht
    rcases Finset.mem_insert.mp he' with e | h
    · omega
    · have := hE _ h
      omega
  · intro u hu v hv e he' hue hve hsum
    have bu := bound _ hu
    have bv := bound _ hv
    rcases Finset.mem_insert.mp he' with rfl | he'
    · have su := big _ hu (by omega)
      have sv := big _ hv (by omega)
      have t := hG.2.2.2.2.2.2.2.2 u (Finset.mem_insert_of_mem su)
        v (Finset.mem_insert_of_mem sv) (by omega)
      exact mem_decor.mpr (Or.inl ((Finset.mem_insert.mp t).resolve_left (by omega)))
    · have := hE _ he'
      omega
  · intro u hu v hv e he' hue hve hsum
    have be := bound _ he'
    have huE := (Finset.mem_insert.mp hu).resolve_left (by omega)
    have hvE := (Finset.mem_insert.mp hv).resolve_left (by omega)
    have bu := hE _ huE
    have bv := hE _ hvE
    apply Finset.mem_insert_of_mem
    rcases mem_decor.mp he' with h | ⟨_,rfl⟩ | ⟨hyt,rfl⟩
    · have := hH _ h
      omega
    · rwa [show u+v-(2*q-1) = 1 by omega]
    · have h2 := (hy hyt).2
      rcases show u+v-(2*q-2) = 1 ∨ u+v-(2*q-2) = 2 by omega with e | e <;>
        rw [e] <;> assumption

-- Use q-1 as a temporary location for one old bit. When q=3 and i=2
-- the two locations coincide, but the old bit is then known to be zero.
theorem ex_code (q : ℕ) :
    ∃ f : Bool × Bool × Finset ℕ → Bool × Bool × Finset ℕ,
      (∀ z : Bool × Bool × Finset ℕ, ExSrc q z.1 z.2.1 z.2.2 →
        ExDst q (f z).1 (f z).2.1 (f z).2.2) ∧
      (∀ z w : Bool × Bool × Finset ℕ, ExSrc q z.1 z.2.1 z.2.2 →
        ExSrc q w.1 w.2.1 w.2.2 → f z = f w → z = w) := by
  let put (i : ℕ) (E : Finset ℕ) :=
    if i ∈ E then insert (q-1) E else insert i E
  let read (i : ℕ) (E : Finset ℕ) :=
    if q-1 ∈ E then E.erase (q-1) else E.erase i
  have put_spec (i : ℕ) (E : Finset ℕ) :
      i ∈ put i E ∧ E ⊆ put i E ∧
        ∀ t ∈ put i E, t = q-1 ∨ t = i ∨ t ∈ E := by
    unfold put
    split
    · rename_i h
      refine ⟨Finset.mem_insert_of_mem h, Finset.subset_insert _ _, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inr ht)
    · exact ⟨Finset.mem_insert_self _ _, Finset.subset_insert _ _,
        fun _ ht => Or.inr (Finset.mem_insert.mp ht)⟩
  have put_read (i : ℕ) (E : Finset ℕ) (hE : q-1 ∉ E) :
      read i (put i E) = E := by
    by_cases hi : i ∈ E
    · simp [read, put, hi, Finset.erase_insert hE]
    · by_cases h : q-1 = i
      · subst i
        simp [read, put, Finset.erase_insert hE]
      · simp [read, put, hi, h, hE, Finset.erase_insert hi]
  let mark (x : Bool) (E : Finset ℕ) :=
    if x = true then insert (q-2) E else E
  have mark_read (x : Bool) (E : Finset ℕ) (hE : q-2 ∉ E) :
      decide (q-2 ∈ mark x E) = x ∧ (mark x E).erase (q-2) = E := by
    cases x <;> simp [mark, hE, Finset.erase_insert hE]
  let f : Bool × Bool × Finset ℕ → Bool × Bool × Finset ℕ := fun z =>
    if z.2.1 = true then (true, true, mark z.1 (put 1 z.2.2))
    else if z.1 = true then (false, true, put 2 z.2.2)
    else (decide (1 ∈ z.2.2), false, insert 1 z.2.2)
  let back : Bool × Bool × Finset ℕ → Bool × Bool × Finset ℕ := fun z =>
    if z.2.1 = true then
      if z.1 = true then (decide (q-2 ∈ z.2.2), true, read 1 (z.2.2.erase (q-2)))
      else (true, false, read 2 z.2.2)
    else (false, false, if z.1 = true then z.2.2 else z.2.2.erase 1)
  have ok : ∀ z : Bool × Bool × Finset ℕ, ExSrc q z.1 z.2.1 z.2.2 →
      ExDst q (f z).1 (f z).2.1 (f z).2.2 ∧ back (f z) = z := by
    rintro ⟨x,y,E⟩ H
    change ExSrc q x y E at H
    obtain ⟨hq, upperE, htop, hx, hy⟩ := H
    cases y with
    | false =>
      cases x with
      | false =>
        change ExDst q (decide (1 ∈ E)) false (insert 1 E) ∧
          back (decide (1 ∈ E), false, insert 1 E) = (false, false, E)
        refine ⟨⟨hq, ?_, Finset.mem_insert_of_mem htop, Finset.mem_insert_self _ _,
            by simp⟩, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · omega
          · exact upperE _ ht
        · by_cases h1 : 1 ∈ E
          · simp [back, h1, Finset.insert_eq_of_mem h1]
          · simp [back, h1, Finset.erase_insert h1]
      | true =>
        obtain ⟨hq3, h1, hnone⟩ := hx rfl
        obtain ⟨h2, hinc, hb⟩ := put_spec 2 E
        change ExDst q false true (put 2 E) ∧
          back (false, true, put 2 E) = (true, false, E)
        refine ⟨⟨hq, ?_, hinc htop, hinc h1, fun _ => ⟨hq3, h2⟩⟩, ?_⟩
        · intro t ht
          rcases hb t ht with he | he | he
          · omega
          · omega
          · exact upperE _ he
        · simp [back, put_read 2 E hnone]
    | true =>
      obtain ⟨hq5, h2, hnone, hfree⟩ := hy rfl
      obtain ⟨h1, hinc, hb⟩ := put_spec 1 E
      have havail : q-2 ∉ put 1 E := by
        intro hh
        rcases hb _ hh with he | he | he
        · omega
        · omega
        · exact hfree he
      obtain ⟨hbit, herase⟩ := mark_read x (put 1 E) havail
      have sub : put 1 E ⊆ mark x (put 1 E) := by
        unfold mark
        split
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
      change ExDst q true true (mark x (put 1 E)) ∧
        back (true, true, mark x (put 1 E)) = (x, true, E)
      refine ⟨⟨hq, ?_, sub (hinc htop), sub h1, fun _ => ⟨by omega, sub (hinc h2)⟩⟩, ?_⟩
      · intro t ht
        have hcase : t = q-2 ∨ t ∈ put 1 E := by
          unfold mark at ht
          split at ht
          · exact Finset.mem_insert.mp ht
          · exact Or.inr ht
        rcases hcase with he | he
        · omega
        rcases hb t he with hu | hu | hu
        · omega
        · omega
        · exact upperE _ hu
      · simp [back, hbit, herase, put_read 1 E hnone]
  refine ⟨f, fun z h => (ok z h).1, ?_⟩
  intro z w hz hw heq
  exact (ok z hz).2.symm.trans ((congrArg back heq).trans (ok w hw).2)

private lemma dec_uniq {q : ℕ} {H K : Finset ℕ} {x y u v : Bool}
    (hq : 2 ≤ q) (hh : ∀ t ∈ H, 2*q < t) (hk : ∀ t ∈ K, 2*q < t)
    (e : decor q H x y = decor q K u v) : H = K ∧ x = u ∧ y = v := by
  have hu : ∀ t, t ∈ H ∨ (x = true ∧ t = 2*q-1) ∨ (y = true ∧ t = 2*q-2) ↔
      t ∈ K ∨ (u = true ∧ t = 2*q-1) ∨ (v = true ∧ t = 2*q-2) := by
    intro t
    rw [← mem_decor, ← mem_decor, e]
  refine ⟨?_,?_,?_⟩
  · ext t
    constructor
    · intro h
      have := hh _ h
      rcases (hu t).mp (.inl h) with k|k|k
      · exact k
      · omega
      · omega
    · intro h
      have := hk _ h
      rcases (hu t).mpr (.inl h) with k|k|k
      · exact k
      · omega
      · omega
  · have i := hu (2*q-1)
    have w : 2*q-1 ∉ H := fun h => by have := hh _ h; omega
    have z : 2*q-1 ∉ K := fun h => by have := hk _ h; omega
    simpa [w,z,show 2*q-1 ≠ 2*q-2 by omega] using i
  · have i := hu (2*q-2)
    have w : 2*q-2 ∉ H := fun h => by have := hh _ h; omega
    have z : 2*q-2 ∉ K := fun h => by have := hk _ h; omega
    simpa [w,z,show 2*q-2 ≠ 2*q-1 by omega] using i

def Special (n m b q : ℕ) (A : Finset ℕ) : Prop :=
  ∃ H : Finset ℕ, ∃ x y : Bool, (∀ t ∈ H, 2*q < t) ∧
    (∃ W, Good n m b (insert 0 H) W) ∧ A = decor q H x y

private theorem ordinary_map (le : LEcount) (n m b q : ℕ)
    (hx : (m,b) ∈ L n) (hn : 2*m < n) (he : q = n-1-b) (A : Finset ℕ) :
    ∃ g : Finset ℕ → Finset ℕ, 0 ∉ A → ¬ Special n m b q A →
      (∀ E, Good n m b (insert 0 A) E → Good (n-1) m b (A.image Nat.pred) (g E)) ∧
      ∀ E F, Good n m b (insert 0 A) E → Good n m b (insert 0 A) F → g E = g F → E = F := by
  by_cases act : 0 ∉ A ∧ ¬ Special n m b q A ∧ ∃ W, Good n m b (insert 0 A) W
  · have low : ∃ t ∈ A, t ≤ 2*q := by
      by_contra! h
      exact act.2.1 ⟨A,false,false,h,act.2.2,by simp [decor]⟩
    obtain ⟨t,ht,htq⟩ := low
    let a := A.min' ⟨t,ht⟩
    have ha : a ∈ A := Finset.min'_mem _ _
    have hA : ∀ x ∈ A, a ≤ x := fun x h => Finset.min'_le _ x h
    have ha1 : 1 ≤ a := by
      by_contra! e
      exact act.1 ((show a = 0 by omega) ▸ ha)
    have ha2 := (hA t ht).trans htq
    obtain ⟨g,gh,gi⟩ := regular_embedding _ _ (pos_fixed le n m b hx hn A a ha hA ha1 (by omega))
    have mem (E) (h : Good n m b (insert 0 A) E) :
        E ∈ (Finset.range n).powerset.filter (fun B => Good n m b (insert 0 A) B) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,h⟩
      intro x hu
      have := h.2.1 _ hu
      have hlt := mem_L.mp hx
      exact Finset.mem_range.mpr (by omega)
    exact ⟨g,fun _ _ => ⟨fun E h => (Finset.mem_filter.mp (gh E (mem E h))).2,
      fun E F h k => gi E F (mem E h) (mem F k)⟩⟩
  · exact ⟨id,fun z s => ⟨fun E h => (act ⟨z,s,E,h⟩).elim, fun _ _ _ _ e => e⟩⟩

private lemma dec_pos {q : ℕ} {H : Finset ℕ} {x y : Bool}
    (hq : 2 ≤ q) (hh : ∀ t ∈ H, 2*q < t) : 0 ∉ decor q H x y := by
  intro h
  rcases mem_decor.mp h with h|h|h
  · have := hh _ h
    omega
  · omega
  · omega

private lemma cut_one {n m b : ℕ} {A E : Finset ℕ} (hx : (m,b) ∈ L n)
    (hq : n-1-b = 1) (ha : 0 ∉ A) (hg : Good n m b (insert 0 A) E) :
    Good (n-1) m b (A.image Nat.pred) (E.image Nat.pred) := by
  obtain ⟨hm,_,hb,_,_,hmb⟩ := mem_L.mp hx
  have he : 0 ∉ E := Finset.disjoint_left.mp hg.2.2.2.2.2.1 (Finset.mem_insert_self _ _)
  have ap (x) (h : x ∈ A) : 1 ≤ x ∧ x ≤ n-1-m := by
    exact ⟨Nat.pos_of_ne_zero (fun e => ha (e ▸ h)),hg.1 _ (Finset.mem_insert_of_mem h)⟩
  have ep (x) (h : x ∈ E) : 1 ≤ x ∧ x ≤ n-1-b :=
    ⟨Nat.pos_of_ne_zero (fun e => he (e ▸ h)),hg.2.1 _ h⟩
  refine core_good hx ap ep ((Finset.mem_insert.mp hg.2.2.1).resolve_left (by omega))
    hg.2.2.2.1 (.inr (hq ▸ hg.2.2.2.1)) ?_
  obtain ⟨hd,hl,hr⟩ := good_core hx hg
  refine ⟨Finset.disjoint_left.mpr (fun {_} h => Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem h)),?_,?_⟩
  · intro x u y v e w xh yh l
    have r := hl _ (Finset.mem_insert_of_mem u) _ (Finset.mem_insert_of_mem v) e w xh yh (by omega)
    exact (Finset.mem_insert.mp r).resolve_left (by omega)
  · intro x u y v e w xh yh l
    exact hr _ u _ v e (Finset.mem_insert_of_mem w) xh yh (by omega)

private def Path343 (n m b q : ℕ) (g : Finset ℕ → Finset ℕ → Finset ℕ)
    (f : Bool × Bool × Finset ℕ → Bool × Bool × Finset ℕ) (A E C B : Finset ℕ) : Prop :=
  (¬ Special n m b q A ∧ C = A ∧ B = g A E) ∨
    (∃ H : Finset ℕ, ∃ x y : Bool, (∀ t ∈ H, 2*q < t) ∧
      (∃ W, Good n m b (insert 0 H) W) ∧ A = decor q H x y ∧ ExSrc q x y E ∧
      C = decor q H (f (x,y,E)).1 (f (x,y,E)).2.1 ∧
      B = (f (x,y,E)).2.2.image Nat.pred)

private lemma from_path {n m b q : ℕ} {g : Finset ℕ → Finset ℕ → Finset ℕ}
    {f : Bool × Bool × Finset ℕ → Bool × Bool × Finset ℕ}
    {A E C B : Finset ℕ} (hp : Path343 n m b q g f A E C B) :
    Special n m b q A ↔ Special n m b q C := by
  rcases hp with ⟨_,rfl,_⟩|⟨H,x,y,h,w,rfl,_,rfl,_⟩
  · rfl
  · exact ⟨fun _ => ⟨H,_,_,h,w,rfl⟩,fun _ => ⟨H,x,y,h,w,rfl⟩⟩

private theorem positive (le : LEcount) (n m b : ℕ) (hx : (m,b) ∈ L n) (hn : 2*m < n) :
    (posF n m b).card ≤ (profiles (n-1) m b).card := by
  obtain ⟨hm,hmn,hb,hbn,hs,hmb⟩ := mem_L.mp hx
  let q := n-1-b
  have he : q = n-1-b := rfl
  have canon {A E} (h : (A,E) ∈ posF n m b) : insert 0 (A.erase 0) = A :=
    Finset.insert_erase (Finset.mem_filter.mp h).2
  have src {A E} (h : (A,E) ∈ posF n m b) : Good n m b (insert 0 (A.erase 0)) E := by
    rw [canon h]
    exact mem_profiles.mp (Finset.mem_filter.mp h).1
  have cancel {A E U V} (h : (A,E) ∈ posF n m b) (k : (U,V) ∈ posF n m b)
      (z : A.erase 0 = U.erase 0) : A = U := by rw [← canon h, z, canon k]
  by_cases q1 : q = 1
  · refine Finset.card_le_card_of_injOn
      (fun z => ((z.1.erase 0).image Nat.pred,z.2.image Nat.pred)) ?_ ?_
    · rintro ⟨A,E⟩ h
      exact mem_profiles.mpr (cut_one hx q1 (Finset.notMem_erase _ _) (src h))
    · rintro ⟨A,E⟩ h ⟨U,V⟩ k e
      have e0 : 0 ∉ E :=
        Finset.disjoint_left.mp (src h).2.2.2.2.2.1 (Finset.mem_insert_self _ _)
      have v0 : 0 ∉ V :=
        Finset.disjoint_left.mp (src k).2.2.2.2.2.1 (Finset.mem_insert_self _ _)
      obtain ⟨eu,ev⟩ := Prod.mk.inj e
      exact Prod.ext (cancel h k (posPred_cancel (Finset.notMem_erase _ _)
        (Finset.notMem_erase _ _) eu)) (posPred_cancel e0 v0 ev)
  have hq : 2 ≤ q := by omega
  choose g hg using ordinary_map le n m b q hx hn he
  obtain ⟨f,hf,fi⟩ := ex_code q
  have ch (A E : Finset ℕ) : ∃ C B : Finset ℕ, 0 ∉ A → Good n m b (insert 0 A) E →
      0 ∉ C ∧ Good (n-1) m b (C.image Nat.pred) B ∧ Path343 n m b q g f A E C B := by
    by_cases s : Special n m b q A
    · obtain ⟨H,x,y,hh,hw,rfl⟩ := s
      refine ⟨decor q H (f (x,y,E)).1 (f (x,y,E)).2.1, (f (x,y,E)).2.2.image Nat.pred,
        fun _ h => ?_⟩
      have hy : q = 2 → y = false := by
        intro h2
        by_contra! u
        have yu : y = true := by cases y <;> first | rfl | contradiction
        have mem : n-1-b ∈ decor q H x y := mem_decor.mpr (.inr (.inr ⟨yu,by omega⟩))
        exact Finset.disjoint_left.mp h.2.2.2.2.2.1 (Finset.mem_insert_of_mem mem) h.2.2.2.1
      have hs' := ex_src hx he hq hy h
      exact ⟨dec_pos hq hh,ex_dst hx hn he hh hw (hf (x,y,E) hs'),
        Or.inr ⟨H,x,y,hh,hw,rfl,hs',rfl,rfl⟩⟩
    · exact ⟨A,g A E,fun h0 h => ⟨h0,(hg A h0 s).1 E h,Or.inl ⟨s,rfl,rfl⟩⟩⟩
  choose c d hcd using ch
  have tr {A E} (h : (A,E) ∈ posF n m b) :=
    hcd (A.erase 0) E (Finset.notMem_erase 0 _) (src h)
  refine Finset.card_le_card_of_injOn (fun z =>
    ((c (z.1.erase 0) z.2).image Nat.pred,d (z.1.erase 0) z.2)) ?_ ?_
  · rintro ⟨A,E⟩ h
    exact mem_profiles.mpr (tr h).2.1
  · rintro ⟨A,E⟩ h ⟨U,V⟩ k e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have eq := posPred_cancel (tr h).1 (tr k).1 h1
    have p := (tr h).2.2
    have r := (tr k).2.2
    have iff' : Special n m b q (A.erase 0) ↔ Special n m b q (U.erase 0) := by
      rw [from_path p,from_path r,eq]
    rcases p with ⟨ns,ac,eg⟩|⟨H,x,y,hh,hw,ax,sa,cx,ex⟩ <;>
      rcases r with ⟨nt,uc,vg⟩|⟨K,u,v,hk,kw,uk,su,cu,vu⟩
    · have au := cancel h k (ac.symm.trans (eq.trans uc))
      subst U
      exact Prod.ext rfl ((hg _ (Finset.notMem_erase _ _) ns).2 _ _ (src h) (src k)
        (eg.symm.trans (h2.trans vg)))
    · exact (ns (iff'.mpr ⟨K,u,v,hk,kw,uk⟩)).elim
    · exact (nt (iff'.mp ⟨H,x,y,hh,hw,ax⟩)).elim
    · obtain ⟨eH,exx,eyy⟩ := dec_uniq hq hh hk (cx.symm.trans (eq.trans cu))
      subst K
      have nz (z : Bool × Bool × Finset ℕ) (s : ExSrc q z.1 z.2.1 z.2.2) :
          0 ∉ (f z).2.2 := by
        intro hu
        have := ((hf z s).2.1 _ hu).1
        omega
      have ee := posPred_cancel (nz (x,y,E) sa) (nz (u,v,V) su) (ex.symm.trans (h2.trans vu))
      have ei := fi (x,y,E) (u,v,V) sa su (Prod.ext exx (Prod.ext eyy ee))
      obtain ⟨rfl,euv⟩ := Prod.mk.inj ei
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj euv
      exact Prod.ext (cancel h k (ax.trans uk.symm)) rfl

def Regular : Prop :=
  ∀ (A : Finset ℕ) (a : ℕ), a ∈ A → (∀ x ∈ A, a ≤ x) → 1 ≤ a →
    ∃ f : Finset ℕ → Finset ℕ, (∀ B, Core 0 (insert 0 A) B →
      Core 1 A (f B) ∧ (1 ∈ A ∨ 1 ∈ f B) ∧ 0 ∉ f B ∧
      (∀ t ≥ a, t ∈ f B ↔ t ∈ B)) ∧
      ∀ B C, Core 0 (insert 0 A) B → Core 0 (insert 0 A) C → f B = f C → B = C

lemma Core.flip {c : ℕ} {A B : Finset ℕ} (h : Core c A B) : Core c B A :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

lemma pred_inj {A B : Finset ℕ} (ha : 0 ∉ A) (hb : 0 ∉ B)
    (he : A.image Nat.pred = B.image Nat.pred) : A = B := by
  have u : ∀ i ∈ A, 1 ≤ i := by
    intro i h
    by_contra! e
    exact ha ((show i=0 by omega) ▸ h)
  have v : ∀ i ∈ B, 1 ≤ i := by
    intro i h
    by_contra! e
    exact hb ((show i=0 by omega) ▸ h)
  ext i
  cases i with
  | zero => simp [ha,hb]
  | succ i => rw [← cut_pred_mem u, ← cut_pred_mem v, he]

lemma reg_maps (lr : Regular) :
    ∃ f : Finset ℕ → Finset ℕ → Finset ℕ,
      ∀ (A : Finset ℕ) (t : ℕ), t ∈ A → 0 ∉ A →
        (∀ B, Core 0 (insert 0 A) B →
          Core 1 A (f A B) ∧ (1 ∈ A ∨ 1 ∈ f A B) ∧ 0 ∉ f A B ∧
          (∀ x ≥ t, x ∈ f A B ↔ x ∈ B)) ∧
        ∀ B C, Core 0 (insert 0 A) B → Core 0 (insert 0 A) C →
          f A B = f A C → B = C := by
  have maps (A : Finset ℕ) : ∃ f : Finset ℕ → Finset ℕ, ∀ t ∈ A, 0 ∉ A →
        (∀ B, Core 0 (insert 0 A) B →
          Core 1 A (f B) ∧ (1 ∈ A ∨ 1 ∈ f B) ∧ 0 ∉ f B ∧
          (∀ x ≥ t, x ∈ f B ↔ x ∈ B)) ∧
        ∀ B C, Core 0 (insert 0 A) B → Core 0 (insert 0 A) C → f B = f C → B = C := by
    by_cases valid : A.Nonempty ∧ 0 ∉ A
    · let a := A.min' valid.1
      have ha : a ∈ A := Finset.min'_mem _ _
      have le : ∀ x ∈ A, a ≤ x := fun x h => Finset.min'_le _ x h
      obtain ⟨f,hf,inj⟩ := lr A a ha le (by
        by_contra! h
        exact valid.2 ((show a = 0 by omega) ▸ ha))
      refine ⟨f,fun t ht _ => ⟨?_,inj⟩⟩
      intro B hb
      obtain ⟨a1,b,c,d⟩ := hf B hb
      exact ⟨a1,b,c,fun x hx => d x ((le _ ht).trans hx)⟩
    · exact ⟨id,fun t ht h => (valid ⟨⟨t,ht⟩,h⟩).elim⟩

  choose f hf using maps
  exact ⟨f,hf⟩

theorem negative (lr : Regular) (n m b : ℕ) (hx : (m,b) ∈ L n) :
    (negF n m b).card ≤ (profiles (n-1) m b).card := by
  obtain ⟨f,hf⟩ := reg_maps lr
  obtain ⟨hm,_,hb,hb',_,hmb⟩ := mem_L.mp hx
  dsimp only at hm hb hb' hmb
  let A (E : Finset ℕ) := insert (n-1) (E.erase 0)
  let g (z : Finset ℕ × Finset ℕ) :=
    ((f (A z.2) z.1).image Nat.pred, (z.2.erase 0).image Nat.pred)
  have az (E) : 0 ∉ A E := by simp [A,show 0 ≠ n-1 by omega]
  have top {P E} (h : (P,E) ∈ negF n m b) : n-1-b ∈ A E := by
    have t := (mem_profiles.mp (Finset.mem_filter.mp h).1).2.2.2.1
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,t⟩)
  have hp {P E} (h : (P,E) ∈ negF n m b) : Core 0 (insert 0 (A E)) P := by
    obtain ⟨hg,h0⟩ := Finset.mem_filter.mp h
    have he : insert 0 (A E) = insert (n-1) E := by
      dsimp only [A]
      rw [Finset.insert_comm,Finset.insert_erase (show 0 ∈ E from h0)]
    rw [he]
    exact (good_core hx (mem_profiles.mp hg)).flip
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · rintro ⟨P,E⟩ h
    change _ ∈ profiles _ _ _
    have hg := mem_profiles.mp (Finset.mem_filter.mp h).1
    obtain ⟨co,one,no,high⟩ := (hf _ _ (top h) (az _)).1 P (hp h)
    have hP (x) (hx' : x ∈ f (A E) P) : 1 ≤ x ∧ x ≤ n-1-m := by
      have hn : x ≠ 0 := fun he => no (he ▸ hx')
      by_cases e : n-1-b ≤ x
      · exact ⟨by omega,hg.1 x ((high _ e).mp hx')⟩
      omega
    have hE (x) (he : x ∈ E.erase 0) : 1 ≤ x ∧ x ≤ n-1-b :=
      ⟨Nat.pos_of_ne_zero (Finset.mem_erase.mp he).1,hg.2.1 _ (Finset.mem_erase.mp he).2⟩
    refine mem_profiles.mpr (core_good hx hP hE
      ((high _ (by omega)).mpr hg.2.2.1) (Finset.mem_erase.mpr ⟨by omega,hg.2.2.2.1⟩)
      ?_ co.flip)
    rcases one with u|u
    · exact Or.inr ((Finset.mem_insert.mp u).resolve_left (by omega))
    exact Or.inl u
  · rintro ⟨P,E⟩ h ⟨Q,F⟩ k eq
    dsimp only [g] at eq
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
    have E0 : 0 ∈ E := (Finset.mem_filter.mp h).2
    have F0 : 0 ∈ F := (Finset.mem_filter.mp k).2
    have ee := pred_inj (Finset.notMem_erase 0 E) (Finset.notMem_erase 0 F) eq2
    have ef : E = F := by
      simpa only [Finset.insert_erase E0,Finset.insert_erase F0] using
        congrArg (fun S : Finset ℕ => insert 0 S) ee
    subst F
    obtain ⟨yes,inj⟩ := hf _ _ (top h) (az _)
    have en := pred_inj (yes P (hp h)).2.2.1 (yes Q (hp k)).2.2.1 eq1
    exact Prod.ext (inj P Q (hp h) (hp k) en) rfl

theorem signs (le : LEcount) (n m b : ℕ) (hx : (m,b) ∈ L n) :
    (2*m < n → (posF n m b).card ≤ (profiles (n-1) m b).card) ∧
    (2*m ≤ n → (negF n m b).card ≤ (profiles (n-1) m b).card) :=
  ⟨positive le n m b hx,fun _ => negative (lift_regular le) n m b hx⟩

end Agg343
end

theorem OMA.solution : OMA.R_oeis_a343419_R3_H2_R1_H3_R1.H1 :=
  Agg343.signs Low343.count_all
