import OMAStatements.S_mo_283401
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace D8Assignment

lemma weighted_selection {A : Type*} [Fintype A] (m c : A → ℝ) (K : ℕ)
    (hm0 : ∀ a, 0 ≤ m a) (hm1 : ∀ a, m a ≤ 1) (hc : ∀ a, 0 ≤ c a)
    (hmass : (K : ℝ) ≤ ∑ a, m a) :
    ∃ S : Finset A, S.card=K ∧ (∑ a ∈ S, c a) ≤ ∑ a, m a*c a := by
  classical
  by_cases hK : K=0
  · refine ⟨∅,by simp [hK],?_⟩
    simp only [Finset.sum_empty]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hm0 a) (hc a))
  have htotal : (∑ a, m a) ≤ (Fintype.card A : ℝ) := by
    calc
      _ ≤ ∑ a : A, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hm1 a)
      _ = _ := by simp
  have hcard : K ≤ (Finset.univ : Finset A).card := by exact_mod_cast hmass.trans htotal
  let C : Finset (Finset A) := Finset.univ.powersetCard K
  have hC : C.Nonempty := by
    obtain ⟨S,hS,hk⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨S,Finset.mem_powersetCard.mpr ⟨hS,hk⟩⟩
  obtain ⟨S,hSC,hmin⟩ := Finset.exists_min_image C (fun S : Finset A => ∑ a ∈ S, c a) hC
  have hScard : S.card=K := (Finset.mem_powersetCard.mp hSC).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard];omega)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S c hSne
  let p := c a
  have hp : 0 ≤ p := hc a
  have hout (b : A) (hb : b ∉ S) : p ≤ c b := by
    let U := insert b (S.erase a)
    have hn : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have hUcard : U.card=K := by
      dsimp [U]
      rw [Finset.card_insert_of_notMem hn,Finset.card_erase_of_mem ha,hScard]
      omega
    have hUC : U ∈ C := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hUcard⟩
    have hbnd := hmin U hUC
    change (∑ a ∈ S, c a) ≤ ∑ a ∈ insert b (S.erase a), c a at hbnd
    rw [Finset.sum_insert hn] at hbnd
    have he := Finset.sum_erase_add S c ha
    dsimp [p]
    linarith
  let η : A → ℝ := fun a => if a ∈ S then 1 else 0
  have hpoint (b : A) : η b*c b ≤ m b*c b+(η b-m b)*p := by
    by_cases hb : b ∈ S
    · simp only [η,if_pos hb,one_mul]
      have hprod := mul_nonneg (sub_nonneg.mpr (hm1 b)) (sub_nonneg.mpr (hmax b hb))
      dsimp [p] at *
      nlinarith
    · simp only [η,if_neg hb,zero_mul]
      have hprod := mul_nonneg (hm0 b) (sub_nonneg.mpr (hout b hb))
      nlinarith
  have hsumc : (∑ a, η a*c a)=∑ a ∈ S, c a := by
    simp [η,ite_mul,Finset.sum_ite_mem]
  have hsumη : (∑ a, η a)=(K : ℝ) := by
    simp [η,Finset.sum_ite_mem,hScard]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset A)) => hpoint a)
  rw [hsumc] at hsum
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,hsumη] at hsum
  have hlast : ((K : ℝ)-(∑ a, m a))*p ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass) hp
  exact ⟨S,hScard,by linarith⟩

end D8Assignment

namespace D8Assignment

lemma rounding {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (w x : A × B → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hx : ∀ e ∈ E, 0 ≤ x e)
    (_hx1 : ∀ e ∈ E, x e ≤ 1)
    (hrow : ∀ a : A, (1/2 : ℝ) ≤ ∑ e ∈ E.filter (fun e => e.1=a), x e ∧
      (∑ e ∈ E.filter (fun e => e.1=a), x e) ≤ 1) :
    ∃ F : Finset (A × B), F ⊆ E ∧
      (∀ a : A, (F.filter (fun e => e.1=a)).card ≤ 1) ∧
      F.card=Nat.floor (∑ e ∈ E, x e) ∧ (∑ e ∈ F, w e) ≤ ∑ e ∈ E, x e*w e := by
  classical
  have hne (a : A) : (E.filter (fun e => e.1=a)).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hb := (hrow a).1
    rw [hz,Finset.sum_empty] at hb
    norm_num at hb
  have hchoose (a : A) : ∃ e : A × B, e ∈ E ∧ e.1=a ∧
      ∀ f ∈ E, f.1=a → w e ≤ w f := by
    obtain ⟨e,he,hmin⟩ := Finset.exists_min_image (E.filter (fun e => e.1=a)) w (hne a)
    refine ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,?_⟩
    intro f hf hfa
    exact hmin f (Finset.mem_filter.mpr ⟨hf,hfa⟩)
  choose e he hfst hmin using hchoose
  let m : A → ℝ := fun a => ∑ f ∈ E.filter (fun f => f.1=a), x f
  let c : A → ℝ := fun a => w (e a)
  have hm0 (a : A) : 0 ≤ m a := by
    dsimp [m]
    linarith [(hrow a).1]
  have hm1 (a : A) : m a ≤ 1 := (hrow a).2
  have hc (a : A) : 0 ≤ c a := hw (e a) (he a)
  have hmass : (∑ a, m a)=∑ f ∈ E, x f :=
    Finset.sum_fiberwise E (fun f : A × B => f.1) x
  have hcost : (∑ a, m a*c a) ≤ ∑ f ∈ E, x f*w f := by
    calc
      _ ≤ ∑ a : A, ∑ f ∈ E.filter (fun f => f.1=a), x f*w f := by
        apply Finset.sum_le_sum
        intro a ha
        dsimp [m,c]
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro f hf
        exact mul_le_mul_of_nonneg_left
          (hmin a f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
          (hx f (Finset.mem_filter.mp hf).1)
      _ = _ := Finset.sum_fiberwise E (fun f : A × B => f.1) (fun f => x f*w f)
  have hK : ((Nat.floor (∑ f ∈ E, x f) : ℕ) : ℝ) ≤ ∑ a, m a := by
    rw [hmass]
    exact Nat.floor_le (Finset.sum_nonneg hx)
  obtain ⟨S,hScard,hSbound⟩ := weighted_selection m c (Nat.floor (∑ f ∈ E, x f)) hm0 hm1 hc hK
  have hei : Function.Injective e := by
    intro a b hab
    simpa only [hfst] using congrArg Prod.fst hab
  let F := S.image e
  refine ⟨F,?_,?_,?_,?_⟩
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact he a
  · intro a
    apply Finset.card_le_one.mpr
    intro f hf g hg
    obtain ⟨b,hb,hbf⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
    obtain ⟨d,hd,hdg⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg).1
    have hba : b=a := (hfst b).symm.trans ((congrArg Prod.fst hbf).trans (Finset.mem_filter.mp hf).2)
    have hda : d=a := (hfst d).symm.trans ((congrArg Prod.fst hdg).trans (Finset.mem_filter.mp hg).2)
    exact hbf.symm.trans ((congrArg e (hba.trans hda.symm)).trans hdg)
  · change (S.image e).card=Nat.floor (∑ f ∈ E, x f)
    rw [Finset.card_image_of_injective _ hei]
    exact hScard
  · change (∑ f ∈ S.image e, w f) ≤ ∑ f ∈ E, x f*w f
    rw [Finset.sum_image (fun a ha b hb h => hei h)]
    exact le_trans hSbound hcost

end D8Assignment

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B instFA instFB instDA instDB E w x hw hx hx1 hrow
  exact D8Assignment.rounding E w x hw hx hx1 hrow
