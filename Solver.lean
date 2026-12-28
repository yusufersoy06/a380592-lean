import Proof
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Football

-- 0 means unknown, v+1 certifies v. No missing entry may masquerade as a zero.
def Cert (v : Nat) := { x : Nat // x ≠ 0 → x = v+1 }
@[inline] def Cert.num {v} (e : Cert v) : Nat := e.val
@[inline] def yes (v : Nat) : Cert v := ⟨v+1, fun _ => rfl⟩
@[inline] def miss (v : Nat) : Cert v := ⟨0, fun h => False.elim (h rfl)⟩
@[inline] def asZero {v : Nat} (h : v = 0) : Cert v := ⟨1,by simp [h]⟩
@[inline] def Cert.change {v w : Nat} (h : v = w) (a : Cert v) : Cert w :=
  ⟨a.val, fun g => by rw [←h]; exact a.property g⟩

@[inline] def combine {x y z t u v : Nat}
    (a : Cert x) (b : Cert y) (c : Cert z) (d : Cert t) (e : Cert u) (f : Cert v) :
    Cert (x+2*y+2*z+t+2*u+v) :=
  if h : a.val ≠ 0 ∧ b.val ≠ 0 ∧ c.val ≠ 0 ∧ d.val ≠ 0 ∧ e.val ≠ 0 ∧ f.val ≠ 0 then
    ⟨a.val+d.val+f.val+2*(b.val+c.val+e.val)-8, by
      obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
      rw [a.property ha,b.property hb,c.property hc,d.property hd,e.property he,f.property hf]
      omega⟩
  else miss _

structure Vec (F : Int → Nat) where
  run : (r : Int) → Cert (F r)
instance {F} : CoeFun (Vec F) (fun _ => (r : Int) → Cert (F r)) := ⟨Vec.run⟩
abbrev Look (n : Nat) := (u v : Score) → Vec (stage n u v)


structure Block (F : Int → Nat) where
  lo : Int
  data : Array Nat
  low : Int
  high : Int
  enabled : Bool
  outside : enabled = true → ∀ r, r < low ∨ r > high → F r = 0
  ok : ∀ i (h : i < data.size), data[i] ≠ 0 → data[i] = F (lo+i) + 1

@[inline] def get {F} (a : Block F) (r : Int) : Cert (F r) :=
  if h : a.lo ≤ r ∧ (r-a.lo).toNat < a.data.size then
    ⟨a.data[(r-a.lo).toNat],by
      have e : a.lo + ((r-a.lo).toNat : Int) = r := by omega
      simpa only [e] using a.ok _ h.2⟩
  else if q : a.enabled = true ∧ (r < a.low ∨ r > a.high) then asZero (a.outside q.1 r q.2) else miss _

def store (n : Nat) (u v : Score) (lo : Int) (size : Nat) (f : Vec (stage n u v)) :
    Block (stage n u v) :=
  let a := Array.ofFn (fun i : Fin size => (f (lo+i.val)).val)
  have ok : ∀ i (h : i < a.size), a[i] ≠ 0 → a[i] = stage n u v (lo+i) + 1 := by
    intro i h
    simp only [a,Array.getElem_ofFn]
    exact (f (lo+i)).property
  if len : u.length + v.length = n then
    let s := u.sum+v.sum
    let l := max 0 (2*games n+4*v.length-s)
    let h := min (6*(v.length:Int)) (3*games n+6*v.length-s)
    ⟨lo,a,l,h,true,by
      intro _ r e
      apply Classical.byContradiction; intro hn
      obtain ⟨w,b,c,d,_⟩ := stageBounds len hn
      dsimp [l,h,s] at e; omega,ok⟩
  else ⟨lo,a,lo,lo,false,by simp,ok⟩

def limit (n : Nat) (u v : Score) (f : Vec (stage n u v)) : Vec (stage n u v) :=
  if len : u.length + v.length = n then
    let s := u.sum+v.sum
    let l := max 0 (2*games n+4*v.length-s)
    let h := min (6*(v.length:Int)) (3*games n+6*v.length-s)
    ⟨fun r => if e : r < l ∨ r > h then
      asZero (by
        apply Classical.byContradiction; intro hn
        obtain ⟨a,b,c,d,_⟩ := stageBounds len hn
        dsimp [l,h,s] at e; omega)
    else f r⟩
  else ⟨fun _ => miss _⟩

def child (n : Nat) (prev : Look n) (u v : Score) (d : Int) :
    Vec (stage n (ins d u) v) :=
  if h : d < 0 ∨ d+6 > 6*(n:Int) then
    if len : (ins d u).length + v.length = n then
      ⟨fun r => asZero (by
        apply Classical.byContradiction; intro hn
        have m := (stageBounds len hn).2.2.2.2 d
          ((insPerm d u).mem_iff.mpr List.mem_cons_self)
        omega)⟩
    else ⟨fun _ => miss _⟩
  else prev (ins d u) v

def next (n : Nat) (prev : Look n) (u : Score) (x : Int) (v : Score) :
    Vec (stage n u (x::v)) :=
  let a := child n prev u v (x-0)
  let b := child n prev u v (x-1)
  let c := child n prev u v (x-3)
  let d := child n prev u v (x-2)
  let e := child n prev u v (x-4)
  let f := child n prev u v (x-6)
  ⟨fun r => Cert.change (transfer n u v x r).symm
    (combine (a (r-6)) (b (r-4)) (c (r-3)) (d (r-2)) (e (r-1)) (f (r-0)))⟩

def base : Look 0 := fun u v => ⟨fun r =>
  if h : u = [] ∧ v = [] then
    Cert.change (show (if r = 0 then 1 else 0) = stage 0 u v r by
      simp [h.1,h.2,stage,row,count]) (yes _)
  else miss _⟩

def reset (n : Nat) (prev : Look n) (u : Score) : Vec (stage (n+1) u []) :=
  let last : Cert (count pair (n+1) u) :=
    Cert.change (symmetric _ (List.reverse_perm u)) (
      match h : u.reverse with
      | [] => yes 1
      | x::xs => prev [] xs x)
  ⟨fun r => if h : r = 0 then
    Cert.change (by simp [stage,row,h]) last
  else asZero (by simp [stage,row,h])⟩

