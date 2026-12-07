import OMAStatements.S_mo_204480
private abbrev E := Function.End ℕ
private def a : E := fun n => 2*n
private def b : E := fun n => n/2
private def c : E := fun n => if n%2=0 then 0 else n/2
private def f : E := fun n => 2*n+1
private def S : Submonoid E := Submonoid.closure ({a,b,c,f} : Set E)
private def A : S := ⟨a, Submonoid.subset_closure (by simp)⟩
private def B : S := ⟨b, Submonoid.subset_closure (by simp)⟩
private def C : S := ⟨c, Submonoid.subset_closure (by simp)⟩
private def F : S := ⟨f, Submonoid.subset_closure (by simp)⟩
private theorem ba : B*A=1 := Subtype.ext <| funext fun n => show 2*n/2=n by omega
private theorem cf : C*F=1 := Subtype.ext <| funext fun n => show (if (2*n+1)%2=0 then 0 else (2*n+1)/2)=n by split <;> omega
private theorem absorb (d : S) : (C*A)*d=C*A := Subtype.ext <| funext fun n => by change (if (2*(d.val n))%2=0 then 0 else _)= (if (2*n)%2=0 then 0 else _); simp
theorem OMA.solution : type_of% @OMA.S_mo_204480.main := by
 letI := (show Set.Countable ({a,b,c,f} : Set E) by simp).to_subtype
 have hc : Countable S := by
   rw [S, Submonoid.closure_eq_mrange]
   exact (Set.countable_range _).to_subtype
 refine ⟨S, inferInstance, hc, ⟨A, ?_⟩, ?_⟩
 · rintro ⟨u,hu⟩
   have hh := congrArg (fun x : S => x.val 1) (hu ▸ u.mul_inv)
   change 2*_ = 1 at hh
   omega
 · intro G _ V _ _ _ ρ g d
   let r : S →* Module.End ℝ V := ρ.comp (MonoidHom.inr G S)
   have hba : r B * r A = 1 := by rw [← map_mul, ba, map_one]
   have hcf : r C * r F = 1 := by rw [← map_mul, cf, map_one]
   have h := congrArg r (absorb d)
   simp only [map_mul] at h
   have hfc := mul_eq_one_comm.mp hcf
   have hd : r d = 1 := by
    simpa only [mul_assoc, ← mul_assoc (r F) (r C), hfc, one_mul, ← mul_assoc (r B) (r A), hba] using congrArg (r B * r F * ·) h
   change ρ (1,d) = 1 at hd
   rw [show (g,d) = (g,1)*(1,d) by simp, map_mul, hd, mul_one]
