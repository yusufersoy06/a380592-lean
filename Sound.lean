import Engine
namespace Football

theorem decode (n : Nat) (b : Built n) (v : Nat) (h : score n b = v+1) :
    answer (n+1) = v := by
  unfold score validSum at h
  split at h
  · omega
  next hn =>
    have he : (values n b.get).map Nat.pred =
        (List.range (n+1)).map (fun (i : Nat) =>
          count legs (n+1) (List.replicate (n+1) (2*(n:Int)+i))) := by
      unfold values
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      let a := result n b.get (2*(n:Int)+i)
      have ha : a.num ≠ 0 := by
        intro h0
        apply hn
        rw [List.contains_iff]
        exact List.mem_map.mpr ⟨i,hi,h0⟩
      change a.val.pred = _
      rw [a.property ha]
      rfl
    rw [he] at h
    unfold answer
    rw [show ((n+1:Nat):Int)-1 = (n:Int) by omega]
    exact Nat.succ.inj h

theorem both_sound (m a b : Nat) (h : both m = (a+1,b+1)) :
    answer (m+1) = a ∧ answer (m+2) = b := by
  exact ⟨decode m (make (m+2) m) a (congrArg Prod.fst h),
    decode (m+1) (level m (m+2) (make (m+2) m).get) b (congrArg Prod.snd h)⟩

#print axioms both_sound
end Football
