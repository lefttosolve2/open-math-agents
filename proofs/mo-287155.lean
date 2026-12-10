-- Upstream: statements/mo-287155.lean (declaration OMA.S_mo_287155.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_287155
import Mathlib

namespace OMA.S_mo_287155

theorem shift_subst (A : Formula) : ∀ c, (A.shift (c + 1)).subst c c = A := by
  induction A with
  | atom p x =>
    intro c
    simp only [Formula.shift, Formula.subst, shiftVar, substVar]
    congr 1
    split_ifs <;> omega
  | one => intro c; rfl
  | zero => intro c; rfl
  | top => intro c; rfl
  | tensor A B ihA ihB => intro c; simp only [Formula.shift, Formula.subst, ihA, ihB]
  | lolli A B ihA ihB => intro c; simp only [Formula.shift, Formula.subst, ihA, ihB]
  | oplus A B ihA ihB => intro c; simp only [Formula.shift, Formula.subst, ihA, ihB]
  | with_ A B ihA ihB => intro c; simp only [Formula.shift, Formula.subst, ihA, ihB]
  | bang A ih => intro c; simp only [Formula.shift, Formula.subst, ih]
  | ex A ih => intro c; simp only [Formula.shift, Formula.subst, ih]

theorem shift_subst0 (A : Formula) : (A.shift 1).subst 0 0 = A := shift_subst A 0

def sem : Formula → Nat → Prop
  | .atom _ _, n => n = 1
  | .one, n => n = 0
  | .zero, _ => False
  | .top, _ => True
  | .tensor A B, n => ∃ a b, sem A a ∧ sem B b ∧ n = a + b
  | .lolli A B, n => ∀ a, sem A a → sem B (n + a)
  | .oplus A B, n => sem A n ∨ sem B n
  | .with_ A B, n => sem A n ∧ sem B n
  | .bang A, n => n = 0 ∧ sem A 0
  | .ex A, n => sem A n

def ctx : List Formula → Nat → Prop
  | [], n => n = 0
  | A :: Δ, n => ∃ a d, sem A a ∧ ctx Δ d ∧ n = a + d

theorem sem_shift (A : Formula) : ∀ c n, sem (A.shift c) n ↔ sem A n := by
  induction A <;> intro c n <;> simp only [Formula.shift, sem, *]

theorem sem_subst (A : Formula) : ∀ c t n, sem (A.subst c t) n ↔ sem A n := by
  induction A <;> intro c t n <;> simp only [Formula.subst, sem, *]

theorem ctx_shift (Δ : List Formula) : ∀ n, ctx (Δ.map (Formula.shift 0)) n ↔ ctx Δ n := by
  induction Δ with
  | nil => intro n; exact Iff.rfl
  | cons A Δ ih => intro n; simp only [List.map_cons, ctx, sem_shift, ih]

theorem ctx_append (Δ₁ Δ₂ : List Formula) : ∀ n,
    ctx (Δ₁ ++ Δ₂) n ↔ ∃ a b, ctx Δ₁ a ∧ ctx Δ₂ b ∧ n = a + b := by
  induction Δ₁ with
  | nil =>
    intro n
    constructor
    · intro h
      exact ⟨0, n, rfl, h, by omega⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      have ha' : a = 0 := ha
      subst ha'
      simpa using hb
  | cons x l ih =>
    intro n
    constructor
    · rintro ⟨c, m, hc, hm, rfl⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := (ih m).1 hm
      exact ⟨c + a, b, ⟨c, a, hc, ha, rfl⟩, hb, by omega⟩
    · rintro ⟨ca, b, ⟨c, a, hc, ha, rfl⟩, hb, rfl⟩
      exact ⟨c, a + b, hc, (ih _).2 ⟨a, b, ha, hb, rfl⟩, by omega⟩

theorem ctx_perm {Δ₁ Δ₂ : List Formula} (hp : List.Perm Δ₁ Δ₂) : ∀ n, ctx Δ₁ n ↔ ctx Δ₂ n := by
  induction hp with
  | nil => intro n; exact Iff.rfl
  | cons x _ ih => intro n; simp only [ctx, ih]
  | swap x y l =>
    intro n
    constructor
    · rintro ⟨a, d, ha, ⟨b, e, hb, he, rfl⟩, rfl⟩
      exact ⟨b, a + e, hb, ⟨a, e, ha, he, rfl⟩, by omega⟩
    · rintro ⟨a, d, ha, ⟨b, e, hb, he, rfl⟩, rfl⟩
      exact ⟨b, a + e, hb, ⟨a, e, ha, he, rfl⟩, by omega⟩
  | trans _ _ ih1 ih2 => intro n; exact (ih1 n).trans (ih2 n)

theorem sound {b : Bool} {Γ Δ : List Formula} {C : Formula} (h : Prov b Γ Δ C) :
    (∀ A ∈ Γ, sem A 0) → ∀ n, ctx Δ n → sem C n := by
  induction h with
  | id Γ A =>
    intro _ n hn
    obtain ⟨a, d, ha, hd, rfl⟩ := hn
    have hd' : d = 0 := hd
    subst hd'
    simpa using ha
  | exchLin hp _ ih => intro hΓ n hn; exact ih hΓ n ((ctx_perm hp n).2 hn)
  | modalSub hs _ ih => intro hΓ n hn; exact ih (fun A hA => hΓ A (hs A hA)) n hn
  | derelict hA _ ih => intro hΓ n hn; exact ih hΓ n ⟨0, n, hΓ _ hA, hn, by simp⟩
  | oneR Γ => intro _ n hn; exact hn
  | oneL _ ih =>
    intro hΓ n hn
    obtain ⟨a, d, ha, hd, rfl⟩ := hn
    have ha' : a = 0 := ha
    subst ha'
    simpa using ih hΓ d hd
  | zeroL Γ Δ C =>
    intro _ n hn
    obtain ⟨a, d, ha, _, _⟩ := hn
    exact ha.elim
  | topR Γ Δ => intro _ _ _; trivial
  | tensorL _ ih =>
    intro hΓ n hn
    obtain ⟨ab, d, ⟨a, b, ha, hb, rfl⟩, hd, rfl⟩ := hn
    exact ih hΓ _ ⟨a, b + d, ha, ⟨b, d, hb, hd, rfl⟩, by omega⟩
  | tensorR _ _ ih1 ih2 =>
    intro hΓ n hn
    obtain ⟨a, b, ha, hb, rfl⟩ := (ctx_append _ _ n).1 hn
    exact ⟨a, b, ih1 hΓ a ha, ih2 hΓ b hb, rfl⟩
  | lolliL _ _ ih1 ih2 =>
    intro hΓ n hn
    obtain ⟨f, m, hf, hm, rfl⟩ := hn
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (ctx_append _ _ m).1 hm
    have e1 := hf d1 (ih1 hΓ d1 h1)
    have e2 := ih2 hΓ (f + d1 + d2) ⟨f + d1, d2, e1, h2, rfl⟩
    rwa [Nat.add_assoc] at e2
  | lolliR _ ih =>
    intro hΓ n hn a ha
    have e := ih hΓ (a + n) ⟨a, n, ha, hn, rfl⟩
    rwa [Nat.add_comm] at e
  | oplusL _ _ ih1 ih2 =>
    intro hΓ n hn
    obtain ⟨a, d, ha | ha, hd, rfl⟩ := hn
    · exact ih1 hΓ _ ⟨a, d, ha, hd, rfl⟩
    · exact ih2 hΓ _ ⟨a, d, ha, hd, rfl⟩
  | oplusR1 _ ih => intro hΓ n hn; exact Or.inl (ih hΓ n hn)
  | oplusR2 _ ih => intro hΓ n hn; exact Or.inr (ih hΓ n hn)
  | withL1 _ ih =>
    intro hΓ n hn
    obtain ⟨a, d, ⟨ha, _⟩, hd, rfl⟩ := hn
    exact ih hΓ _ ⟨a, d, ha, hd, rfl⟩
  | withL2 _ ih =>
    intro hΓ n hn
    obtain ⟨a, d, ⟨_, ha⟩, hd, rfl⟩ := hn
    exact ih hΓ _ ⟨a, d, ha, hd, rfl⟩
  | withR _ _ ih1 ih2 => intro hΓ n hn; exact ⟨ih1 hΓ n hn, ih2 hΓ n hn⟩
  | exL _ ih =>
    intro hΓ n hn
    obtain ⟨a, d, ha, hd, rfl⟩ := hn
    have e := ih (by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
      exact (sem_shift Y 0 0).2 (hΓ Y hY)) _ ⟨a, d, ha, (ctx_shift _ d).2 hd, rfl⟩
    exact (sem_shift _ 0 _).1 e
  | exR t _ ih =>
    intro hΓ n hn
    have e := (sem_subst _ 0 t n).1 (ih hΓ n hn)
    exact e
  | bangL _ ih =>
    intro hΓ n hn
    obtain ⟨a, d, ⟨ha0, hA⟩, hd, rfl⟩ := hn
    subst ha0
    have e := ih (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · exact hA
      · exact hΓ X hX) d hd
    simpa using e
  | bangR _ ih =>
    intro hΓ n hn
    have hn' : n = 0 := hn
    subst hn'
    exact ⟨rfl, ih hΓ 0 rfl⟩
  | modalTensorL _ ih =>
    intro hΓ n hn
    obtain ⟨a, b, ha, hb, hab⟩ := hΓ _ List.mem_cons_self
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    exact ih (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · exact ha
      rcases List.mem_cons.1 hX with rfl | hX
      · exact hb
      · exact hΓ X (List.mem_cons_of_mem _ hX)) n hn
  | modalOplusL _ _ ih1 ih2 =>
    intro hΓ n hn
    rcases hΓ _ List.mem_cons_self with h | h
    · exact ih1 (by
        intro X hX
        rcases List.mem_cons.1 hX with rfl | hX
        · exact h
        · exact hΓ X (List.mem_cons_of_mem _ hX)) n hn
    · exact ih2 (by
        intro X hX
        rcases List.mem_cons.1 hX with rfl | hX
        · exact h
        · exact hΓ X (List.mem_cons_of_mem _ hX)) n hn
  | modalZeroL Γ Δ C =>
    intro hΓ
    exact (hΓ _ List.mem_cons_self).elim
  | modalExL _ ih =>
    intro hΓ n hn
    have hA := hΓ _ List.mem_cons_self
    refine (sem_shift _ 0 n).1 (ih ?_ n ((ctx_shift _ n).2 hn))
    intro X hX
    rcases List.mem_cons.1 hX with rfl | hX
    · exact hA
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
      exact (sem_shift Y 0 0).2 (hΓ Y (List.mem_cons_of_mem _ hY))
  | cutLin _ _ _ ih1 ih2 =>
    intro hΓ n hn
    obtain ⟨a, b, ha, hb, rfl⟩ := (ctx_append _ _ n).1 hn
    exact ih2 hΓ _ ⟨a, b, ih1 hΓ a ha, hb, rfl⟩
  | cutModal _ _ _ ih1 ih2 =>
    intro hΓ n hn
    refine ih2 ?_ n hn
    intro X hX
    rcases List.mem_cons.1 hX with rfl | hX
    · exact ih1 hΓ 0 rfl
    · exact hΓ X hX

def Fm : Formula := .lolli .one (.tensor (.atom 0 0) (.atom 1 0))

def Lset : List Formula :=
  [.bang Fm, Fm, .tensor (.atom 0 0) (.atom 1 0), .atom 0 0, .atom 1 0]

def wt (A : Formula) : Int :=
  if A = .atom 0 0 then 1 else if A = .atom 1 0 then -1 else 0

theorem inv {Γ Δ : List Formula} {C : Formula} (h : Prov false Γ Δ C) :
    (∀ A ∈ Γ, A = Fm) → (∀ A ∈ Δ, A ∈ Lset) → (C = .atom 0 0 ∨ C = .one) →
      (Δ.map wt).sum = wt C := by
  induction h with
  | id Γ A => intro _ _ _; simp
  | exchLin hp _ ih =>
    intro hΓ hΔ hC
    rw [← (hp.map wt).sum_eq]
    exact ih hΓ (fun A hA => hΔ A (hp.subset hA)) hC
  | modalSub hs _ ih => intro hΓ hΔ hC; exact ih (fun A hA => hΓ A (hs A hA)) hΔ hC
  | derelict hA _ ih =>
    intro hΓ hΔ hC
    have hF := hΓ _ hA
    subst hF
    have e := ih hΓ (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · simp [Lset]
      · exact hΔ X hX) hC
    simpa [wt, Fm] using e
  | oneR Γ => intro _ _ _; simp [wt]
  | oneL _ ih =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | zeroL Γ Δ C =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | topR Γ Δ => intro _ _ hC; simp at hC
  | tensorL _ ih =>
    intro hΓ hΔ hC
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have e := ih hΓ (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · simp [Lset]
      rcases List.mem_cons.1 hX with rfl | hX
      · simp [Lset]
      · exact hΔ X (List.mem_cons_of_mem _ hX)) hC
    simp only [List.map_cons, List.sum_cons] at e ⊢
    have w1 : wt (.atom 0 0) = 1 := by simp [wt]
    have w2 : wt (.atom 1 0) = -1 := by simp [wt]
    have w3 : wt (.tensor (.atom 0 0) (.atom 1 0)) = 0 := by simp [wt]
    rw [w1, w2] at e
    rw [w3]
    omega
  | tensorR _ _ _ _ => intro _ _ hC; simp at hC
  | lolliL _ _ ih1 ih2 =>
    intro hΓ hΔ hC
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have e1 := ih1 hΓ (fun X hX => hΔ X (by simp [hX])) (Or.inr rfl)
    have e2 := ih2 hΓ (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · simp [Lset]
      · exact hΔ X (by simp [hX])) hC
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at e1 e2 ⊢
    have w0 : wt .one = 0 := by simp [wt]
    have w3 : wt (.tensor (.atom 0 0) (.atom 1 0)) = 0 := by simp [wt]
    have w4 : wt (.lolli .one (.tensor (.atom 0 0) (.atom 1 0))) = 0 := by simp [wt]
    rw [w0] at e1
    rw [w3] at e2
    rw [w4]
    omega
  | lolliR _ _ => intro _ _ hC; simp at hC
  | oplusL _ _ _ _ =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | oplusR1 _ _ => intro _ _ hC; simp at hC
  | oplusR2 _ _ => intro _ _ hC; simp at hC
  | withL1 _ _ =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | withL2 _ _ =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | withR _ _ _ _ => intro _ _ hC; simp at hC
  | exL _ _ =>
    intro _ hΔ _
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
  | exR t _ _ => intro _ _ hC; simp at hC
  | bangL _ ih =>
    intro hΓ hΔ hC
    have hm := hΔ _ List.mem_cons_self
    simp [Lset, Fm] at hm
    subst hm
    have e := ih (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · rfl
      · exact hΓ X hX) (fun X hX => hΔ X (List.mem_cons_of_mem _ hX)) hC
    simp only [List.map_cons, List.sum_cons]
    rw [e]
    simp [wt]
  | bangR _ _ => intro _ _ hC; simp at hC
  | modalTensorL _ _ =>
    intro hΓ _ _
    have hm := hΓ _ List.mem_cons_self
    simp [Fm] at hm
  | modalOplusL _ _ _ _ =>
    intro hΓ _ _
    have hm := hΓ _ List.mem_cons_self
    simp [Fm] at hm
  | modalZeroL Γ Δ C =>
    intro hΓ _ _
    have hm := hΓ _ List.mem_cons_self
    simp [Fm] at hm
  | modalExL _ _ =>
    intro hΓ _ _
    have hm := hΓ _ List.mem_cons_self
    simp [Fm] at hm
  | cutLin hb _ _ _ _ => exact absurd hb (by decide)
  | cutModal hb _ _ _ _ => exact absurd hb (by decide)

theorem dI {b : Bool} {Γ : List Formula} {A : Formula} (h : A ∈ Γ) : Prov b Γ [] A :=
  Prov.derelict h (Prov.id Γ A)

theorem part1 (A B : Formula) :
    (Prov true [] [.bang (.tensor A B)] (.tensor (.bang A) (.bang B)) ∧
        Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.tensor A B))) ∧
      (Prov true [] [.bang (.oplus A B)] (.oplus (.bang A) (.bang B)) ∧
        Prov true [] [.oplus (.bang A) (.bang B)] (.bang (.oplus A B))) ∧
      (Prov true [] [.bang (.ex A)] (.ex (.bang A)) ∧
        Prov true [] [.ex (.bang A)] (.bang (.ex A))) ∧
      (Prov true [] [.bang .one] .one ∧ Prov true [] [.one] (.bang .one)) ∧
      (Prov true [] [.bang .zero] .zero ∧ Prov true [] [.zero] (.bang .zero)) ∧
      (Prov true [] [.bang A] A ∧
        Prov true [] [.bang A] (.bang (.bang A)) ∧
        Prov true [] [.bang A] (.tensor (.bang A) (.bang A)) ∧
        Prov true [] [.bang A] .one) ∧
      (Prov true [] [.bang (.with_ A B)] (.tensor (.bang A) (.bang B)) ∧
        Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.with_ A B))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Prov.bangL (Prov.modalTensorL (Prov.tensorR (Δ₁ := []) (Δ₂ := [])
      (Prov.bangR (dI (by simp))) (Prov.bangR (dI (by simp)))))
  · exact Prov.tensorL (Prov.bangL (Prov.bangL (Prov.bangR (Prov.tensorR (Δ₁ := []) (Δ₂ := [])
      (dI (by simp)) (dI (by simp))))))
  · exact Prov.bangL (Prov.modalOplusL (Prov.oplusR1 (Prov.bangR (dI (by simp))))
      (Prov.oplusR2 (Prov.bangR (dI (by simp)))))
  · exact Prov.oplusL (Prov.bangL (Prov.bangR (Prov.oplusR1 (dI (by simp)))))
      (Prov.bangL (Prov.bangR (Prov.oplusR2 (dI (by simp)))))
  · refine Prov.bangL (Prov.modalExL ?_)
    show Prov true [A] [] (Formula.ex (Formula.bang (A.shift 1)))
    refine Prov.exR 0 ?_
    show Prov true [A] [] (Formula.bang ((A.shift 1).subst 0 0))
    rw [shift_subst0]
    exact Prov.bangR (dI (by simp))
  · refine Prov.exL ?_
    show Prov true [] [Formula.bang A] (Formula.bang (Formula.ex (A.shift 1)))
    refine Prov.bangL (Prov.bangR (Prov.exR 0 ?_))
    show Prov true [A] [] ((A.shift 1).subst 0 0)
    rw [shift_subst0]
    exact dI (by simp)
  · exact Prov.bangL (Prov.oneR _)
  · exact Prov.oneL (Prov.bangR (Prov.oneR _))
  · exact Prov.bangL (Prov.modalZeroL _ _ _)
  · exact Prov.zeroL _ _ _
  · exact Prov.bangL (dI (by simp))
  · exact Prov.bangL (Prov.bangR (Prov.bangR (dI (by simp))))
  · exact Prov.bangL (Prov.tensorR (Δ₁ := []) (Δ₂ := [])
      (Prov.bangR (dI (by simp))) (Prov.bangR (dI (by simp))))
  · exact Prov.bangL (Prov.oneR _)
  · exact Prov.bangL (Prov.tensorR (Δ₁ := []) (Δ₂ := [])
      (Prov.bangR (Prov.derelict (A := .with_ A B) (by simp) (Prov.withL1 (Prov.id _ _))))
      (Prov.bangR (Prov.derelict (A := .with_ A B) (by simp) (Prov.withL2 (Prov.id _ _)))))
  · exact Prov.tensorL (Prov.bangL (Prov.bangL (Prov.bangR
      (Prov.withR (dI (by simp)) (dI (by simp))))))

theorem part2 :
    ¬ Prov true [] [] .zero ∧
      ¬ Prov true [] [.atom 0 0] .one ∧
      ¬ Prov true [] [.atom 0 0] (.tensor (.atom 0 0) (.atom 0 0)) ∧
      ¬ Prov true [] [.atom 0 0] (.bang (.atom 0 0)) := by
  have hc : ctx [.atom 0 0] 1 := ⟨1, 0, rfl, rfl, rfl⟩
  have hΓ : ∀ A ∈ ([] : List Formula), sem A 0 := fun _ h => absurd h List.not_mem_nil
  refine ⟨fun h => sound h hΓ 0 rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : (1 : Nat) = 0 := sound h hΓ 1 hc
    omega
  · obtain ⟨a, b, ha, hb, e⟩ := sound h hΓ 1 hc
    have ha' : a = 1 := ha
    have hb' : b = 1 := hb
    omega
  · have e := (sound h hΓ 1 hc).1
    omega

theorem part3 :
    Prov true [] [.bang (.lolli .one (.tensor (.atom 0 0) (.atom 1 0)))] (.atom 0 0) ∧
      ¬ Prov false [] [.bang (.lolli .one (.tensor (.atom 0 0) (.atom 1 0)))] (.atom 0 0) := by
  constructor
  · refine Prov.bangL (Prov.cutModal (A := .tensor (.atom 0 0) (.atom 1 0)) rfl ?_ ?_)
    · exact Prov.derelict (A := Fm) (by simp [Fm])
        (Prov.lolliL (Δ₁ := []) (Δ₂ := []) (Prov.oneR _) (Prov.id _ _))
    · exact Prov.modalTensorL (dI (by simp))
  · intro h
    have e := inv h (fun _ hA => absurd hA List.not_mem_nil) (by simp [Lset, Fm]) (Or.inl rfl)
    simp [wt] at e

end OMA.S_mo_287155

open OMA.S_mo_287155 in
theorem OMA.solution : type_of% @OMA.S_mo_287155.main :=
  ⟨part1, part2, part3⟩
