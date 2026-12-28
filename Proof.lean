import Std
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Football
abbrev Score := List Int
abbrev Cont := Score → Nat
abbrev Op := (Int → Int → Nat) → Nat

def match3 : Op := fun f => f 3 0 + f 1 1 + f 0 3
def legs : Op := fun f => match3 fun a b => match3 fun c d => f (a+c) (b+d)
def pair : Op := fun f =>
  f 6 0 + 2*f 4 1 + 2*f 3 3 + f 2 2 + 2*f 1 4 + f 0 6

theorem grouped : legs = pair := by
  funext f
  simp only [legs,match3,pair, Int.reduceAdd]
  omega

theorem exchange (f : Int → Int → Int → Int → Nat) :
    pair (fun a b => pair (f a b)) =
    pair (fun c d => pair (fun a b => f a b c d)) := by
  simp only [pair]
  omega

theorem reversePair (f : Int → Int → Nat) :
    pair f = pair (fun a b => f b a) := by
  simp only [pair]; omega

def row (op : Op) (r : Int) : Score → Cont → Nat
  | [], K => if r = 0 then K [] else 0
  | x::xs, K => op fun a b => row op (r-a) xs (fun ys => K ((x-b)::ys))

-- At most n teams remain. A short fuel supply rejects a nonempty league.
def count (op : Op) : Nat → Cont
  | 0, xs => if xs = [] then 1 else 0
  | _+1, [] => 1
  | n+1, x::xs => row op x xs (count op n)

theorem rowLinear (xs : Score) (r : Int) (K : Int → Int → Cont) :
    row pair r xs (fun ys => pair (fun a b => K a b ys)) =
    pair (fun a b => row pair r xs (K a b)) := by
  induction xs generalizing r K with
  | nil => by_cases h : r = 0 <;> simp [row,h,pair]
  | cons x xs ih =>
    simp only [row]
    rw [exchange (fun a b c d => row pair (r-c) xs (fun ys => K a b ((x-d)::ys)))]
    apply congrArg pair; funext a b
    exact ih (r-a) (fun c d ys => K c d ((x-b)::ys))

theorem rowComm (xs : Score) (r s : Int) (K : Cont) :
    row pair r xs (fun ys => row pair s ys K) =
    row pair s xs (fun ys => row pair r ys K) := by
  induction xs generalizing r s K with
  | nil => by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [row,hr,hs]
  | cons x xs ih =>
    simp only [row]
    have e (u v : Int) :
        row pair u xs (fun ys => pair (fun c d =>
          row pair (s-c) ys (fun zs => K ((v-d)::zs)))) =
        pair (fun c d => row pair u xs (fun ys =>
          row pair (s-c) ys (fun zs => K ((v-d)::zs)))) :=
      rowLinear xs u (fun c d ys => row pair (s-c) ys (fun zs => K ((v-d)::zs)))
    simp only [e]
    rw [exchange (fun a b c d => row pair (r-a) xs
      (fun ys => row pair (s-c) ys (fun zs => K ((x-b-d)::zs))))]
    apply congrArg pair; funext c d
    rw [rowLinear xs (s-c) (fun a b ys => row pair (r-a) ys
      (fun zs => K ((x-d-b)::zs)))]
    apply congrArg pair; funext a b
    rw [show x-b-d = x-d-b by omega]
    exact ih (r-a) (s-c) _

def Sym (K : Cont) := ∀ {xs ys : Score}, xs.Perm ys → K xs = K ys

theorem rowPerm {xs ys : Score} (h : xs.Perm ys) (r : Int) (K : Cont)
    (hk : Sym K) : row pair r xs K = row pair r ys K := by
  induction h generalizing r K with
  | nil => rfl
  | cons x _ ih =>
    simp only [row]; apply congrArg pair; funext a b
    exact ih _ _ (fun h => hk (.cons _ h))
  | swap x y zs =>
    simp only [row]
    rw [exchange (fun a b c d => row pair (r-a-c) zs
      (fun us => K ((y-b)::(x-d)::us)))]
    apply congrArg pair; funext c d
    apply congrArg pair; funext a b
    rw [show r-a-c = r-c-a by omega]
    congr 1; funext us
    exact hk (.swap _ _ _)
  | trans _ _ ih ig => exact (ih r K hk).trans (ig r K hk)

theorem rowNext (r : Int) (xs : Score) (y : Int) (n : Nat) :
    row pair r xs (fun zs => count pair (n+1) (y::zs)) =
    row pair r xs (fun zs => row pair y zs (count pair n)) := rfl

theorem swapFirst (n : Nat) (x y : Int) (zs : Score) :
    count pair n (x::y::zs) = count pair n (y::x::zs) := by
  match n with
  | 0 => simp [count]
  | 1 =>
    have zero (r : Int) (l : Score) : row pair r l (fun _ => 0) = 0 := by
      induction l generalizing r with
      | nil => simp [row]
      | cons _ _ ih => simp [row,ih,pair]
    simp only [count,row,List.cons_ne_nil, ↓reduceIte,zero]
  | n+2 =>
    simp only [count,row]
    rw [reversePair (fun a b => row pair (x-a) zs
      (fun us => row pair (y-b) us (count pair n)))]
    apply congrArg pair; funext a b
    exact rowComm zs (x-b) (y-a) _

theorem symmetric (n : Nat) : Sym (count pair n) := by
  induction n with
  | zero =>
    intro xs ys h
    by_cases e : xs = []
    · subst xs; simp at h; subst ys; rfl
    · have g : ys ≠ [] := by intro h'; subst ys; simp at h; contradiction
      simp [count,e,g]
  | succ n ih =>
    intro xs ys h
    induction h with
    | nil => rfl
    | cons x h _ => exact rowPerm h x _ ih
    | swap _ _ _ => exact swapFirst _ _ _ _
    | trans _ _ a b => exact a.trans b


def stage (n : Nat) (pre post : Score) (r : Int) :=
  row pair r post (fun zs => count pair n (pre ++ zs))

def ins (x : Int) : Score → Score
  | [] => [x]
  | a::l => if a ≤ x then x::a::l else a::ins x l

theorem insPerm (x : Int) (l : Score) : (ins x l).Perm (x::l) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    simp only [ins]; split
    · exact .refl _
    · exact (.trans (.cons _ ih) (.swap _ _ _))

theorem transfer (n : Nat) (u v : Score) (x r : Int) :
    stage n u (x::v) r =
    pair (fun a b => stage n (ins (x-b) u) v (r-a)) := by
  unfold stage; rw [row]
  apply congrArg pair; funext a b
  congr 1; funext zs
  apply symmetric
  exact List.perm_middle.trans ((insPerm _ _).append_right _).symm

theorem lastEdge (n : Nat) (u : Score) (x r : Int) :
    stage (n+1) u [x] r =
    pair (fun a b => if r = a then
      match (ins (x-b) u).reverse with
      | [] => 1
      | y::ys => stage n [] ys y
      else 0) := by
  rw [transfer]
  apply congrArg pair; funext a b
  simp only [stage,row, List.append_nil, List.nil_append,show r-a = 0 ↔ r = a by omega]
  rw [symmetric (n+1) (List.reverse_perm (ins (x-b) u)).symm]
  cases (ins (x-b) u).reverse <;> rfl

theorem feasiblePair {f : Int → Int → Nat} (h : pair f ≠ 0) :
    ∃ a b : Int, 0 ≤ a ∧ a ≤ 6 ∧ 0 ≤ b ∧ b ≤ 6 ∧
      4 ≤ a+b ∧ a+b ≤ 6 ∧ f a b ≠ 0 := by
  unfold pair at h
  by_cases h1 : f 6 0 = 0
  · by_cases h2 : f 4 1 = 0
    · by_cases h3 : f 3 3 = 0
      · by_cases h4 : f 2 2 = 0
        · by_cases h5 : f 1 4 = 0
          · exact ⟨0,6,by omega⟩
          · exact ⟨1,4,by omega⟩
        · exact ⟨2,2,by omega⟩
      · exact ⟨3,3,by omega⟩
    · exact ⟨4,1,by omega⟩
  · exact ⟨6,0,by omega⟩

theorem feasibleRow {xs : Score} {r : Int} {K : Cont} (h : row pair r xs K ≠ 0) :
    0 ≤ r ∧ r ≤ 6 * (xs.length : Int) ∧
    ∃ ys : Score, K ys ≠ 0 ∧ ys.length = xs.length ∧
    4*(xs.length : Int) ≤ r+xs.sum-ys.sum ∧
    r+xs.sum-ys.sum ≤ 6*(xs.length : Int) ∧
    ∀ x ∈ xs, ∃ y ∈ ys, y ≤ x ∧ x ≤ y+6 := by
  induction xs generalizing r K with
  | nil =>
    simp [row] at h
    exact ⟨by omega,by simp [h.1],[],h.2,rfl,by simp [h.1]⟩
  | cons x xs ih =>
    rw [row] at h
    obtain ⟨a,b,ha,hb,hc,hd,he,hf,hg⟩ := feasiblePair h
    obtain ⟨i,j,ys,k,l,m,o,g⟩ := ih hg
    simp only [List.length_cons,List.sum_cons]
    refine ⟨by omega,by omega,(x-b)::ys,k,by simp [l],?_,?_,?_⟩
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; omega
    · intro z hz
      rcases List.mem_cons.mp hz with e | e
      · exact ⟨x-b,by simp,by omega⟩
      · obtain ⟨y,hy,hy'⟩ := g z e
        exact ⟨y,List.mem_cons_of_mem _ hy,hy'⟩

def games : Nat → Int
  | 0 => 0
  | n+1 => games n + 2*n

theorem bounds (n : Nat) (xs : Score) (len : xs.length = n) (h : count pair n xs ≠ 0) :
    2*games n ≤ xs.sum ∧ xs.sum ≤ 3*games n ∧
    ∀ x ∈ xs, 0 ≤ x ∧ x+6 ≤ 6*(n:Int) := by
  induction n generalizing xs with
  | zero => simp at len; simp [len,games]
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp at len; rw [count] at h
      obtain ⟨i,j,ys,k,l,m,o,g⟩ := feasibleRow h
      obtain ⟨w,t,f⟩ := ih ys (l.trans len) k
      simp only [games,List.sum_cons]
      refine ⟨by omega,by omega,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · omega
      · obtain ⟨y,hy,yz⟩ := g z e
        have := f y hy
        omega

theorem stageBounds {n : Nat} {u v : Score} {r : Int}
    (len : u.length + v.length = n) (h : stage n u v r ≠ 0) :
    0 ≤ r ∧ r ≤ 6*(v.length:Int) ∧
    2*games n+4*(v.length:Int) ≤ r+u.sum+v.sum ∧
    r+u.sum+v.sum ≤ 3*games n+6*(v.length:Int) ∧
    ∀ d ∈ u, 0 ≤ d ∧ d+6 ≤ 6*(n:Int) := by
  obtain ⟨i,j,ys,k,l,m,o,_⟩ := feasibleRow h
  obtain ⟨w,t,f⟩ := bounds n (u++ys) (by simp [l,len]) k
  have ap : (u ++ ys).sum = u.sum + ys.sum := by
    suffices ∀ l : Score, (l ++ ys).sum = l.sum + ys.sum from this u
    intro u
    induction u with
    | nil => simp
    | cons a u ih => simp [ih,Int.add_assoc]
  rw [ap] at w t
  exact ⟨i,j,by omega,by omega,fun d hd => f d (List.mem_append_left _ hd)⟩

def answer (n : Nat) :=
  ((List.range n).map (fun (i : Nat) => count legs n (List.replicate n (2*((n:Int)-1)+i)))).sum

theorem common11 (p : Int)
    (h : count legs 11 (List.replicate 11 p) ≠ 0) : 20 ≤ p ∧ p ≤ 30 := by
  rw [grouped] at h
  have := bounds 11 _ (List.length_replicate ..) h
  simp [List.replicate_succ, games] at this
  omega
theorem common12 (p : Int)
    (h : count legs 12 (List.replicate 12 p) ≠ 0) : 22 ≤ p ∧ p ≤ 33 := by
  rw [grouped] at h
  have := bounds 12 _ (List.length_replicate ..) h
  simp [List.replicate_succ, games] at this
  omega
