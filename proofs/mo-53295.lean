import OMAStatements.S_mo_53295
import Mathlib

open OMA.S_mo_53295 Relation
namespace CubeWire
private abbrev Config (n : ℕ) := Fin n → Fin n → Fin n
private def W {n : ℕ} (f : Config n) (i k : Fin n) (p : Cell (4*n)) : Prop :=
  (p.1.val = 4*i.val ∧ p.2.2.val = 2*k.val) ∨
  (∃ j : Fin n, f i j = k ∧ p.1.val = 4*i.val+2 ∧ p.2.1.val = 2*j.val) ∨
  (p.1.val = 4*i.val+1 ∧ p.2.2.val = 2*k.val ∧ ∃ j : Fin n, f i j = k ∧ p.2.1.val = 2*j.val)

private theorem separate {n} {f : Config n} {i k i' k'} {p q : Cell (4*n)}
    (a : W f i k p) (b : W f i' k' q) (h : p = q ∨ FaceAdj p q) : i = i' ∧ k = k' := by
  have hd : p.1.val ≤ q.1.val+1 ∧ q.1.val ≤ p.1.val+1 ∧ p.2.1.val ≤ q.2.1.val+1 ∧ q.2.1.val ≤ p.2.1.val+1 ∧ p.2.2.val ≤ q.2.2.val+1 ∧ q.2.2.val ≤ p.2.2.val+1 := by
    rcases h with rfl | h
    · omega
    unfold FaceAdj at h
    rcases h with ⟨h,e,g⟩ | ⟨e,h,g⟩ | ⟨e,g,h⟩ <;> rcases h with h|h <;> simp_all <;> omega
  rcases a with ⟨ax,az⟩ | ⟨j,hj,ax,ay⟩ | ⟨ax,az,j,hj,ay⟩ <;>
    rcases b with ⟨bx,bz⟩ | ⟨l,hl,bx,byy⟩ | ⟨bx,bz,l,hl,byy⟩ <;>
    have hi : i = i' := Fin.ext (by omega) <;> subst i' <;> refine ⟨rfl, ?_⟩ <;>
    first | exact Fin.ext (by omega) | (have hjl : j = l := Fin.ext (by omega); subst l; exact hj.symm.trans hl)

private def occupied {n} (f : Config n) (p : Cell (4*n)) := ∃ i k, W f i k p
private def edge {n} (f : Config n) (p q : Cell (4*n)) := FaceAdj p q ∧ (occupied f p ↔ occupied f q)
private theorem adjSym {s} {p q : Cell s} (h : FaceAdj p q) : FaceAdj q p := by
  unfold FaceAdj at *
  tauto
private instance {n} (f : Config n) : Std.Symm (edge f) := ⟨fun _ _ h => ⟨adjSym h.1,h.2.symm⟩⟩
private noncomputable def assembly {n} (f : Config n) : Assembly (4*n) := by
  classical
  refine { piece := ⟨ReflTransGen (edge f), ⟨fun _ => .refl, fun h => ReflTransGen.stdSymm.symm _ _ h, fun h g => h.trans g⟩⟩
           color := fun p => decide (occupied f p)
           color_const := ?_
           connected := ?_
           valid := ?_ }
  · intro p q h
    change ReflTransGen (edge f) p q at h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (congrArg (fun P : Prop => decide P) (propext e.2))
  · intro p q h
    change ReflTransGen (fun x y => FaceAdj x y ∧ ReflTransGen (edge f) x y) p q
    exact ReflTransGen.mono (r := edge f) (fun _ _ e => ⟨e.1,.single e⟩) p q h
  · intro p q h hn he
    apply hn
    exact .single ⟨h,by simpa using he⟩

private theorem preserves {n} {f : Config n} {i k p q} (a : W f i k p) (h : (assembly f).piece.r p q) : W f i k q := by
  change ReflTransGen (edge f) p q at h
  induction h with
  | refl => exact a
  | tail _ e ih =>
    obtain ⟨u,v,b⟩ := e.2.mp ⟨i,k,ih⟩
    obtain ⟨rfl,rfl⟩ := separate ih b (Or.inr e.1)
    exact b

private theorem chain {n} {f : Config n} {i k} {m : ℕ} (u : ∀ t : ℕ, t ≤ m → Cell (4*n))
    (hw : ∀ t h, W f i k (u t h)) (ha : ∀ t (h : t < m), FaceAdj (u t (by omega)) (u (t+1) h)) :
    (assembly f).piece.r (u 0 (by omega)) (u m (by omega)) := by
  change ReflTransGen (edge f) _ _
  have aux (t : ℕ) (ht : t ≤ m) : ReflTransGen (edge f) (u 0 (by omega)) (u t ht) := by
    induction t with
    | zero => exact .refl
    | succ t ih => exact (ih (by omega)).tail ⟨ha t ht,iff_of_true ⟨i,k,hw ..⟩ ⟨i,k,hw ..⟩⟩
  exact aux m le_rfl

private def pin {n} (i j : Fin n) : Boundary (4*n) := ⟨(⟨4*i.val+2,by omega⟩,⟨2*j.val,by omega⟩,⟨0,by have := i.isLt; omega⟩),by unfold OnBoundary; simp⟩
private def bus {n} (i k : Fin n) : Boundary (4*n) := ⟨(⟨4*i.val,by omega⟩,⟨0,by have := i.isLt; omega⟩,⟨2*k.val,by omega⟩),by unfold OnBoundary; simp⟩

private theorem link {n} (f : Config n) (i j : Fin n) :
    (boundaryPartition (assembly f)).r (pin i j) (bus i (f i j)) := by
  let k := f i j
  let a : ∀ t : ℕ, t ≤ 2*k.val → Cell (4*n) := fun t h => (⟨4*i.val+2,by omega⟩,⟨2*j.val,by omega⟩,⟨t,by omega⟩)
  let b : ∀ t : ℕ, t ≤ 2*j.val → Cell (4*n) := fun t h => (⟨4*i.val,by omega⟩,⟨t,by omega⟩,⟨2*k.val,by omega⟩)
  have A := chain (f := f) (i := i) (k := k) a (fun t h => Or.inr (Or.inl ⟨j,rfl,rfl,rfl⟩)) (fun t h => Or.inr (Or.inr ⟨rfl,rfl,Or.inl rfl⟩))
  have B := chain (f := f) (i := i) (k := k) b (fun t h => Or.inl ⟨rfl,rfl⟩) (fun t h => Or.inr (Or.inl ⟨rfl,Or.inl rfl,rfl⟩))
  let mid : Cell (4*n) := (⟨4*i.val+1,by omega⟩,⟨2*j.val,by omega⟩,⟨2*k.val,by omega⟩)
  have w : occupied f mid := ⟨i,k,Or.inr (Or.inr ⟨rfl,rfl,j,rfl,rfl⟩)⟩
  have h₁ : edge f (a _ le_rfl) mid := ⟨Or.inl ⟨Or.inr rfl,rfl,rfl⟩, iff_of_true ⟨i,k,Or.inr (Or.inl ⟨j,rfl,rfl,rfl⟩)⟩ w⟩
  have h₂ : edge f mid (b _ le_rfl) := ⟨Or.inl ⟨Or.inr rfl,rfl,rfl⟩, iff_of_true w ⟨i,k,Or.inl ⟨rfl,rfl⟩⟩⟩
  exact (assembly f).piece.trans ((assembly f).piece.trans A (ReflTransGen.single h₁)) ((assembly f).piece.trans (ReflTransGen.single h₂) ((assembly f).piece.symm B))

private theorem inj {n} : Function.Injective (fun f : Config n => boundaryPartition (assembly f)) := by
  intro f g eq
  funext i j
  have H := link f i j
  rw [show boundaryPartition (assembly f) = boundaryPartition (assembly g) from eq] at H
  have w : W g i (g i j) (pin i j).val := Or.inr (Or.inl ⟨j,rfl,rfl,rfl⟩)
  have v := preserves w H
  have z : W g i (f i j) (bus i (f i j)).val := Or.inl ⟨rfl,rfl⟩
  exact (separate z v (Or.inl rfl)).2
end CubeWire

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53295.main) := by
  classical
  rintro ⟨M,hM⟩
  let n := M^16+1
  letI : Finite (Setoid (Boundary (4*n))) := Finite.of_injective (fun t : Setoid (Boundary (4*n)) => t.r) (fun _ _ h => Setoid.ext (fun x y => iff_of_eq (congrFun (congrFun h x) y)))
  have H := Set.ncard_le_ncard (s := Set.range (fun f : CubeWire.Config n => boundaryPartition (CubeWire.assembly f))) (t := Set.range (boundaryPartition (s := 4*n))) (by rintro _ ⟨f,rfl⟩; exact ⟨_,rfl⟩)
  rw [Set.ncard_range_of_injective CubeWire.inj, Nat.card_eq_fintype_card] at H
  simp only [CubeWire.Config,Fintype.card_fun,Fintype.card_fin] at H
  have h := H.trans (hM (4*n))
  rw [← Nat.pow_mul,show (4*n)^2 = 16*(n*n) by ring,Nat.pow_mul M] at h
  exact (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_left (show M^16 < n by dsimp [n]; omega) (by dsimp [n]; positivity))
