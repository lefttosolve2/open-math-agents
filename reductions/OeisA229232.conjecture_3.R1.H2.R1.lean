import OMAReductions.R_OeisA229232_conjecture_3_R1

/-! Split the largest vertex's two prime neighbors from the spanning-path extension. -/

-- Credit: @magnusbjorklof

namespace OMA.R_OeisA229232_conjecture_3_R1_H2_R1

set_option maxRecDepth 8192 in
private theorem seed :
    ∃ π : Equiv.Perm (Fin 16), ∀ (i : Fin 16) (hi : i.val+1<16),
      (2*((π i).val+1)*((π ⟨i.val+1,hi⟩).val+1)+1).Prime := by
  let f : Fin 16 → Fin 16 := ![0,14,10,8,9,13,11,7,15,5,12,2,6,4,3,1]
  have hf : Function.Injective f := by
    change ∀ i j : Fin 16, f i = f j → i=j
    decide
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),?_⟩
  change ∀ (i : Fin 16) (hi : i.val+1<16),
    (2*((f i).val+1)*((f ⟨i.val+1,hi⟩).val+1)+1).Prime
  decide

private theorem close {n : ℕ} (hn : 16 ≤ n) (π : Equiv.Perm (Fin n))
    (path : ∀ (i : Fin n) (hi : i.val+1<n),
      (2*((π i).val+1)*((π ⟨i.val+1,hi⟩).val+1)+1).Prime)
    (first : (2*(n+1)*((π ⟨0,by omega⟩).val+1)+1).Prime)
    (last : (2*(n+1)*((π ⟨n-1,by omega⟩).val+1)+1).Prime) :
    ∃ σ : Equiv.Perm (Fin (n+1)), ∀ i : Fin (n+1),
      (2*((σ i).val+1)*((σ ⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩).val+1)+1).Prime := by
  let σ : Equiv.Perm (Fin (n+1)) :=
    finSuccEquivLast.trans ((Equiv.optionCongr π).trans finSuccEquivLast.symm)
  have old (j : Fin n) : σ j.castSucc = (π j).castSucc := by simp [σ]
  have new : σ (Fin.last n) = Fin.last n := by simp [σ]
  refine ⟨σ,fun i => ?_⟩
  by_cases small : i.val+1<n
  · let j : Fin n := ⟨i.val,by omega⟩
    let k : Fin n := ⟨i.val+1,small⟩
    have e : i=j.castSucc := rfl
    have e' : (⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))=k.castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [e',e,old,old]
    exact path j small
  by_cases endpos : i.val=n
  · have e : i=Fin.last n := Fin.ext endpos
    let z : Fin n := ⟨0,by omega⟩
    have e' : (⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))=z.castSucc :=
      Fin.ext (by simp [endpos,z])
    rw [e',e,new,old]
    exact first
  · let j : Fin n := ⟨n-1,by omega⟩
    have e : i=j.castSucc := Fin.ext (by dsimp [j]; omega)
    have e' : (⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))=Fin.last n :=
      Fin.ext (by change (i.val+1)%(n+1)=n; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [e',e,new,old]
    simpa [j,Nat.mul_right_comm] using last

/-- Two distinct primes of the form 2 v k + 1 with 1 ≤ k < v.
These are the two neighbors that any prime cycle must give its largest vertex. -/
def H1 : Prop := ∀ n : ℕ, 16 ≤ n →
  ∃ x y : Fin n, x ≠ y ∧
    (2*(n+1)*(x.val+1)+1).Prime ∧ (2*(n+1)*(y.val+1)+1).Prime

/-- Rearrange an existing prime path so that both ends can meet the new vertex,
provided it has at least two eligible neighbors. The path may use a different
pair of eligible ends. -/
def H2 : Prop := ∀ n : ℕ, ∀ h : 16 ≤ n,
  (∃ x y : Fin n, x ≠ y ∧
    (2*(n+1)*(x.val+1)+1).Prime ∧ (2*(n+1)*(y.val+1)+1).Prime) →
  (∃ π : Equiv.Perm (Fin n), ∀ (i : Fin n) (hi : i.val+1<n),
    (2*((π i).val+1)*((π ⟨i.val+1,hi⟩).val+1)+1).Prime) →
  ∃ π : Equiv.Perm (Fin n),
    (∀ (i : Fin n) (hi : i.val+1<n),
      (2*((π i).val+1)*((π ⟨i.val+1,hi⟩).val+1)+1).Prime) ∧
    (2*(n+1)*((π ⟨0,by omega⟩).val+1)+1).Prime ∧
    (2*(n+1)*((π ⟨n-1,by omega⟩).val+1)+1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_3_R1.H2 := by
  intro h1 h2 n hn _ hn16
  have work (m : ℕ) (hm : 16 ≤ m) :
      ∃ π : Equiv.Perm (Fin (m+1)), ∀ i : Fin (m+1),
        (2*((π i).val+1)*((π ⟨(i.val+1)%(m+1),Nat.mod_lt _ (by omega)⟩).val+1)+1).Prime := by
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨π,hp,ha,hb⟩ := h2 16 (by decide) (h1 16 (by decide)) seed
      exact close (by decide) π hp ha hb
    | succ m hm ih =>
      obtain ⟨σ,hs⟩ := ih
      have path (i : Fin (m+1)) (hi : i.val+1 < m+1) :
          (2*((σ i).val+1)*((σ ⟨i.val+1,hi⟩).val+1)+1).Prime := by
        simpa only [Nat.mod_eq_of_lt hi] using hs i
      obtain ⟨π,hp,ha,hb⟩ := h2 (m+1) (by omega) (h1 (m+1) (by omega)) ⟨σ,path⟩
      exact close (by omega) π hp ha hb
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact work m (by omega)

end OMA.R_OeisA229232_conjecture_3_R1_H2_R1
