import OMAStatements.S_mo_37725
import Mathlib.Tactic

open OMA.S_mo_37725 Finset

private theorem before_eq {n} {r s : Rows n} (i : Fin n)
    (h : ∀ j, j < i → r j = s j) : before r i = before s i := by
  unfold before
  congr 1
  ext j
  by_cases hj : j < i
  · simp [hj,h j hj]
  · simp [hj]

private theorem choose_bound {d k : ℕ} (hk : k ≤ 2) : d.choose k ≤ slots d := by
  interval_cases k <;> simp [slots]

private noncomputable def encode {n} {g r : Rows n} (h : Cycle g r) : Word g :=
  fun i =>
    let k := (r i).card
    let t := (g i).powersetCard k
    let a : t := ⟨r i,mem_powersetCard.mpr ⟨(h.1 i).1,rfl⟩⟩
    let j := t.equivFin a
    ⟨j.val,lt_of_lt_of_le j.isLt (by
      rw [card_powersetCard]
      exact choose_bound (by have := (h.1 i).2; dsimp [k]; omega))⟩

private theorem enc_lt {n} {g r : Rows n} (h : Cycle g r) (i : Fin n) :
    ((encode h) i).val < ((g i).powersetCard ((r i).card)).card := by
  exact (((g i).powersetCard ((r i).card)).equivFin
    ⟨r i,mem_powersetCard.mpr ⟨(h.1 i).1,rfl⟩⟩).isLt

private theorem enc_read {n} {g r : Rows n} (h : Cycle g r) (i : Fin n) :
    unrank (g i) ((r i).card) ((encode h) i).val = r i := by
  unfold unrank
  rw [dif_pos (enc_lt h i)]
  simp [encode]

private theorem read_injective {n} (s : Finset (Fin n)) (k a b : ℕ)
    (ha : a < (s.powersetCard k).card) (hb : b < (s.powersetCard k).card)
    (eq : unrank s k a = unrank s k b) : a = b := by
  let t := s.powersetCard k
  unfold unrank at eq
  rw [dif_pos ha,dif_pos hb] at eq
  have he : t.equivFin.symm ⟨a,ha⟩ = t.equivFin.symm ⟨b,hb⟩ := Subtype.ext eq
  exact congrArg Fin.val (t.equivFin.symm.injective he)

private theorem recovered {n} {g r : Rows n} (h : Cycle g r) (t : ℕ) :
    ∀ i : Fin n, i.val < t → scan g (encode h) t i = r i := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro i hi
    by_cases he : i.val = t
    · have hh := before_eq (r := scan g (encode h) t) (s := r) i
        (fun j hj => ih j (by change j.val < i.val at hj; omega))
      have cnt := (h.1 i).2
      simpa [scan,he,hh,show 2-before r i = (r i).card by omega] using enc_read h i
    · simpa [scan,he] using ih i (by omega)

private theorem stable {n} (g : Rows n) (w : Word g) (t u : ℕ) (htu : t ≤ u)
    (i : Fin n) (hi : i.val < t) : scan g w u i = scan g w t i := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih => simpa [scan,show i.val ≠ u by omega] using ih

private theorem final_read {n} (g : Rows n) (w : Word g) (i : Fin n) :
    scan g w n i = unrank (g i) (2-before (scan g w n) i) (w i).val := by
  have hh := before_eq (r := scan g w n) (s := scan g w i.val) i
    (fun j hj => stable g w i.val n (Nat.le_of_lt i.isLt) j hj)
  rw [hh,stable g w (i.val+1) n i.isLt i (by omega)]
  simp [scan]

theorem OMA.solution : type_of% @OMA.S_mo_37725.main := by
  classical
  intro n _ g _
  have unique (r : Rows n) (h : Cycle g r) :
      ∃! w : Word g, Accept g w ∧ scan g w n = r := by
    have hr : scan g (encode h) n = r := funext fun i => recovered h n i i.isLt
    refine ⟨encode h,⟨?_,hr⟩,?_⟩
    · change Cycle g (scan g (encode h) n) ∧ _
      rw [hr]
      refine ⟨h,fun i => ?_⟩
      have cnt := (h.1 i).2
      rw [show 2-before r i = (r i).card by omega]
      exact enc_lt h i
    · intro w hw
      funext i
      apply Fin.ext
      have hw' := hw.1.2 i
      have read := final_read g w i
      rw [hw.2] at hw' read
      have cnt := (h.1 i).2
      rw [show 2-before r i = (r i).card by omega] at hw' read
      exact read_injective _ _ _ _ hw' (enc_lt h i) (read.symm.trans (enc_read h i).symm)
  refine ⟨unique,?_,by simp [Fintype.card_pi]⟩
  apply Finset.card_bij (fun w _ => scan g w n)
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
  · intro w hw v hv he
    have h := (mem_filter.mp hw).2
    exact (unique _ h.1).unique ⟨h,rfl⟩ ⟨(mem_filter.mp hv).2,he.symm⟩
  · intro r hr
    obtain ⟨w,hw⟩ := (unique r (mem_filter.mp hr).2).exists
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw.1⟩,hw.2⟩