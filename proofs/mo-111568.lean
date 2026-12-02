import OMAStatements.S_mo_111568

open OMA.S_mo_111568

namespace RingCode

theorem hist_congr {n : ℕ} (l : List (Word n)) {f g : Word n → Level n}
    (h : ∀ x ∈ l, f x=g x) : hist l f = hist l g := by
  unfold hist
  congr 1
  exact List.map_congr_left (fun x hx => by rw [h x hx])

theorem table_exact {n : ℕ} (l : List (Word n)) (nd : l.Nodup) (s : Signature n) :
    s ∈ table l ↔ ∃ f : Word n → Level n, hist l f=s := by
  classical
  induction l generalizing s with
  | nil =>
    simp only [table,Finset.mem_singleton,hist,List.map_nil,List.sum_nil]
    constructor
    · intro h; exact ⟨fun _ => 0,h.symm⟩
    · rintro ⟨_,e⟩; exact e.symm
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [table,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨e,t,ht,rfl⟩
      obtain ⟨f,rfl⟩ := (ih nd _).mp ht
      let g := Function.update f x e
      have eg : hist xs g=hist xs f := hist_congr xs (fun w hw => by
        have ne : w≠x := fun eq => fresh (eq ▸ hw)
        simp [g,Function.update_of_ne ne])
      exact ⟨g,by simpa [hist,g] using congrArg (fun t => bump x e + t) eg⟩
    · rintro ⟨f,rfl⟩
      exact ⟨f x,hist xs f,(ih nd _).mpr ⟨_,rfl⟩,by simp [hist]⟩

theorem hist_univ {n : ℕ} (f : Word n → Level n) (a : Option (Fin n)) (e : Level n) :
    hist (words n) f a e = (Finset.univ.filter (fun w : Word n => f w=e ∧ flag w a=true)).card := by
  classical
  have ev (l : List (Word n)) : hist l f a e =
      (l.map (fun w => if f w=e ∧ flag w a=true then 1 else 0)).sum := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [List.map_cons,List.sum_cons]
      change bump w (f w) a e + hist l f a e = _ + _
      rw [ih]
      by_cases he : f w=e <;> simp [bump,he,Ne.symm]
  rw [ev]
  simp [words]

theorem fibers_perm {n : ℕ} (f : Word n → Level n)
    (h : hist (words n) f none = hist (words n) edgeCount none) :
    ∃ dec : Equiv.Perm (Word n), ∀ w, edgeCount (dec w) = f w := by
  classical
  have cnt (e : Level n) : Fintype.card {w : Word n // f w=e} =
      Fintype.card {w : Word n // edgeCount w=e} := by
    have he := congrFun h e
    simpa [hist_univ,flag,Fintype.card_subtype] using he
  let pick := fun e => Fintype.equivOfCardEq (cnt e)
  let perm := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight pick).trans (Equiv.sigmaFiberEquiv edgeCount))
  exact ⟨perm,fun w => (pick (f w) ⟨w,rfl⟩).property⟩

theorem candidates_exact (n : ℕ) (s : Signature n) : s∈candidates n ↔
    ∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s := by
  classical
  rw [candidates,Finset.mem_filter,table_exact (words n) (Finset.nodup_toList _)]
  constructor
  · rintro ⟨⟨f,rfl⟩,h⟩
    obtain ⟨d,hd⟩ := fibers_perm f h
    exact ⟨d,hist_congr _ (fun w _ => hd w)⟩
  · rintro ⟨d,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    funext e
    simp only [hist_univ,flag,and_true,Function.comp_apply]
    apply Finset.card_bij' (fun w _ => d w) (fun w _ => d.symm w) <;> simp_all

theorem expand_mass {n : ℕ} (f : Word n → Level n) (T : ℝ) (a : Option (Fin n)) :
    levelsum T (hist (words n) f) a =
    ∑ w : Word n, if flag w a then mass T (f w) else 0 := by
  classical
  unfold levelsum
  simp_rw [hist_univ]
  calc
    _ = ∑ e : Level n, ∑ w : Word n, if f w=e ∧ flag w a=true then mass T e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      cases flag w a <;> simp [eq_comm (a := f w)]

theorem cost_decode {n : ℕ} (T : ℝ) (d : Equiv.Perm (Word n)) :
    cost T (hist (words n) (edgeCount ∘ d))=gibbsEntropy T d := by
  classical
  unfold cost gibbsEntropy
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_mass,expand_mass]
  simp only [flag,Function.comp_apply,if_true]
  rfl

theorem optimal_code (n : ℕ) (T : ℝ) :
    ∃ s∈candidates n, (∀ t∈candidates n, cost T s≤cost T t) ∧
      (∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s) ∧
      ∀ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d)=s →
        ∀ c : Equiv.Perm (Word n), gibbsEntropy T d ≤ gibbsEntropy T c := by
  classical
  have ne : (candidates n).Nonempty := ⟨_,(candidates_exact _ _).mpr ⟨Equiv.refl _,rfl⟩⟩
  obtain ⟨s,hs,least⟩ := (candidates n).exists_min_image (cost T) ne
  exact ⟨s,hs,least,(candidates_exact _ _).mp hs,fun d hd c => by
    rw [← cost_decode T d,← cost_decode T c,hd]
    exact least _ ((candidates_exact _ _).mpr ⟨c,rfl⟩)⟩

theorem state_bound {n : ℕ} (l : List (Word n)) (nd : l.Nodup) :
    (table l).card ≤ (l.length+1)^((n+1)^2) := by
  classical
  have bound (f : Word n → Level n) (a : Option (Fin n)) (e : Level n) (ws : List (Word n)) :
      hist ws f a e ≤ ws.length := by
    induction ws with
    | nil => exact Nat.zero_le _
    | cons w ws ih =>
      change bump w (f w) a e + hist ws f a e ≤ ws.length+1
      unfold bump
      split <;> omega
  have entry (s : ↥(table l)) (a : Option (Fin n)) (e : Level n) : s.val a e < l.length+1 := by
    obtain ⟨f,ef⟩ := (table_exact l nd s.val).mp s.property
    rw [←ef]
    exact Nat.lt_succ_of_le (bound f a e l)
  let encode := fun (s : ↥(table l)) a e => (⟨s.val a e,entry s a e⟩ : Fin (l.length+1))
  have inj : Function.Injective encode := by
    intro s t h
    apply Subtype.ext
    funext a e
    exact congrArg Fin.val (congrFun (congrFun h a) e)
  have h := Fintype.card_le_of_injective encode inj
  simpa [Fintype.card_fun,Level,pow_mul, pow_two] using h

end RingCode

theorem OMA.solution : type_of% @OMA.S_mo_111568.main :=
  ⟨RingCode.candidates_exact,fun n T _ => RingCode.optimal_code n T,fun _ => RingCode.state_bound⟩
