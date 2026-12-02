import OMAReductions.R_oeis_a352801_R1
import Mathlib.FieldTheory.Cardinality

namespace OMA.P_oeis_a352801_R1_H1

open OMA.S_oeis_a352801

abbrev Pt (K : Type) := (K × K) ⊕ Option K
private abbrev aff {K : Type} (x y : K) : Pt K := Sum.inl (x,y)
private abbrev infPt {K : Type} (m : K) : Pt K := Sum.inr (some m)
private abbrev topPt {K : Type} : Pt K := Sum.inr none

private def inc {K : Type} [Field K] : Pt K → Pt K → Prop
  | .inl (x,y), .inl (u,v) => y+v=x*u
  | .inl (x,_), .inr (some m) => x=m
  | .inr (some m), .inl (x,_) => x=m
  | .inr none, .inr _ | .inr _, .inr none => True
  | _, _ => False

private theorem symmInc {K : Type} [Field K] (i j : Pt K) : inc i j ↔ inc j i := by
  rcases i with ⟨x,y⟩ | (_|m) <;> rcases j with ⟨u,v⟩ | (_|s) <;> simp [inc, add_comm, mul_comm]

private theorem commonAA {K : Type} [Field K] (x y u v : K) (h : aff x y ≠ aff u v) :
    ∃ c : Pt K, ∀ j, inc (aff x y) j → inc (aff u v) j → j=c := by
  by_cases he : x=u
  · subst u
    have hne : y ≠ v := fun e => h (e ▸ rfl)
    refine ⟨infPt x, ?_⟩
    rintro (⟨a,b⟩ | (_|m)) h1 h2
    · change y+b=x*a at h1
      change v+b=x*a at h2
      exact (hne (add_right_cancel (h1.trans h2.symm))).elim
    · exact False.elim h1
    · change x=m at h1
      subst m; rfl
  · let z := (y-v)/(x-u)
    refine ⟨aff z (x*z-y), ?_⟩
    rintro (⟨a,b⟩ | (_|m)) h1 h2
    · change y+b=x*a at h1
      change v+b=u*a at h2
      have ha : a=z := by
        apply (eq_div_iff (sub_ne_zero.mpr he)).mpr
        linear_combination h2-h1
      have hb : b = x*z-y := by rw [← ha]; linear_combination h1
      rw [ha,hb]
    · exact False.elim h1
    · exact (he (h1.trans h2.symm)).elim

private theorem commonAI {K : Type} [Field K] (x y m : K) :
    ∃ c : Pt K, ∀ j, inc (aff x y) j → inc (infPt m) j → j=c := by
  refine ⟨aff m (x*m-y), ?_⟩
  rintro (⟨a,b⟩ | (_|t)) h1 h2
  · change a=m at h2
    subst a
    change y+b=x*m at h1
    rw [show b=x*m-y by linear_combination h1]
  · exact False.elim h1
  · exact False.elim h2

private theorem commonAT {K : Type} [Field K] (x y : K) :
    ∃ c : Pt K, ∀ j, inc (aff x y) j → inc topPt j → j=c := by
  refine ⟨infPt x, ?_⟩
  rintro (⟨a,b⟩ | (_|t)) h1 h2
  · exact False.elim h2
  · exact False.elim h1
  · change x=t at h1; subst t; rfl

private theorem commonII {K : Type} [Field K] (m t : K) (h : m ≠ t) :
    ∃ c : Pt K, ∀ j, inc (infPt m) j → inc (infPt t) j → j=c := by
  refine ⟨topPt, ?_⟩
  rintro (⟨a,b⟩ | (_|s)) h1 h2
  · exact (h (h1.symm.trans h2)).elim
  · rfl
  · exact False.elim h1

private theorem commonIT {K : Type} [Field K] (m : K) :
    ∃ c : Pt K, ∀ j, inc (infPt m) j → inc topPt j → j=c := by
  refine ⟨topPt, ?_⟩
  rintro (⟨a,b⟩ | (_|s)) h1 h2
  · exact False.elim h2
  · rfl
  · exact False.elim h1

private theorem uniqueColumn {K : Type} [Field K] (i k : Pt K) (h : i ≠ k) :
    ∃ c : Pt K, ∀ j, inc i j → inc k j → j=c := by
  rcases i with ⟨x,y⟩ | (_|m) <;> rcases k with ⟨u,v⟩ | (_|t)
  · exact commonAA x y u v h
  · exact commonAT x y
  · exact commonAI x y t
  · obtain ⟨c,hc⟩ := commonAT u v; exact ⟨c,fun j hj hk => hc j hk hj⟩
  · exact (h rfl).elim
  · obtain ⟨c,hc⟩ := commonIT t; exact ⟨c,fun j hj hk => hc j hk hj⟩
  · obtain ⟨c,hc⟩ := commonAI u v m; exact ⟨c,fun j hj hk => hc j hk hj⟩
  · exact commonIT m
  · exact commonII m t (fun e => h (e ▸ rfl))


private def neighbor {K : Type} [Field K] : Pt K → Option K → Pt K
  | .inl (x,y), some u => aff u (x*u-y)
  | .inl (x,_), none => infPt x
  | .inr (some m), some v => aff m v
  | .inr (some _), none => topPt
  | .inr none, some m => infPt m
  | .inr none, none => topPt

private theorem neighbor_inj {K : Type} [Field K] (i : Pt K) :
    Function.Injective (neighbor i) := by
  rcases i with ⟨x,y⟩ | (_|m) <;> rintro (_|a) (_|b) he <;> simp_all [neighbor, aff, infPt, topPt]

private theorem neighbor_inc {K : Type} [Field K] (i : Pt K) (t : Option K) :
    inc i (neighbor i t) := by
  rcases i with ⟨x,y⟩ | (_|m) <;> rcases t with (_|a) <;>
    simp [inc, neighbor, aff, infPt, topPt]

private theorem neighbor_surj {K : Type} [Field K] {i j : Pt K} (h : inc i j) :
    ∃ t : Option K, neighbor i t=j := by
  rcases i with ⟨x,y⟩ | (_|m) <;> rcases j with ⟨u,v⟩ | (_|s)
  · refine ⟨some u, ?_⟩
    change y+v=x*u at h
    simp [neighbor,aff, show x*u-y=v by linear_combination -h]
  · exact False.elim h
  · exact ⟨none, by change x=s at h; simp [neighbor,infPt,h]⟩
  · exact False.elim h
  · exact ⟨none,rfl⟩
  · exact ⟨some s,rfl⟩
  · exact ⟨some v, by change u=m at h; simp [neighbor,aff,h]⟩
  · exact ⟨none,rfl⟩
  · exact False.elim h

/-- A symmetric incidence design on the points of the finite projective plane. -/
theorem regularDesign (q : ℕ) (hq : IsPrimePow q) :
    ∃ S : Finset (Fin (q*q+q+1) × Fin (q*q+q+1)), Symm S ∧ RectFree S ∧
      ∀ i : Fin (q*q+q+1), (S.filter fun p => p.1 = i).card = q+1 := by
  classical
  let K := Fin q
  obtain ⟨field⟩ := (Fintype.nonempty_field_iff (α := K)).mpr (by simpa [K] using hq)
  let : Field K := field
  let n := q*q+q+1
  have cardK : Fintype.card K=q := Fintype.card_fin q
  have cardP : Fintype.card (Fin n) = Fintype.card (Pt K) := by
    simp [n,Pt,cardK, Nat.add_assoc]
  let e := Fintype.equivOfCardEq cardP
  let S := Finset.univ.filter fun p : Fin n × Fin n => inc (e p.1) (e p.2)
  have hm (i j : Fin n) : (i,j) ∈ S ↔ inc (e i) (e j) := by simp [S]
  have hs : Symm S := by intro i j; simpa only [hm] using symmInc (e i) (e j)
  have hr : RectFree S := by
    intro i k j l hik hjl rect
    simp only [hm] at rect
    obtain ⟨a,b,c,d⟩ := rect
    obtain ⟨w, hw⟩ := uniqueColumn (e i) (e k) (e.injective.ne hik)
    exact hjl (e.injective ((hw _ a c).trans (hw _ b d).symm))
  have row (i : Fin n) : (S.filter fun p => p.1 = i).card = q+1 := by
    have he : (Finset.univ : Finset (Option K)).card = (S.filter fun p => p.1 = i).card := by
      apply Finset.card_bij (fun t _ => (i, e.symm (neighbor (e i) t)))
      · intro t _
        simpa [S] using neighbor_inc (e i) t
      · intro t _ s _ eq
        exact neighbor_inj (e i) (e.symm.injective (congrArg Prod.snd eq))
      · rintro ⟨k,j⟩ hp
        obtain ⟨hj, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨t, ht⟩ := neighbor_surj ((hm _ _).mp hj)
        exact ⟨t, Finset.mem_univ _, by simp [ht]⟩
    simpa [cardK] using he.symm
  exact ⟨S,hs,hr,row⟩

end OMA.P_oeis_a352801_R1_H1

theorem OMA.solution : OMA.R_oeis_a352801_R1.H1 := by
  exact OMA.P_oeis_a352801_R1_H1.regularDesign
