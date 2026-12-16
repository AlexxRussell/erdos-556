module

public import Erdos556Lib.EvenPaths

@[expose] public section

/-! Closing exterior paths against either arc of a longest cycle. -/
open SimpleGraph Finset
namespace Even556
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {n k : ℕ} {f : Fin n → V}

/-- The modular successor includes the edge from the last vertex to the first. -/
theorem HasC.copy (h : HasC G S n) (hn : 3 ≤ n) : cycleGraph n ⊑ G := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  obtain ⟨g,c⟩ := h
  have he (a : Fin (m+2)) : G.Adj (g a) (g (a+1)) := by
    have eq : a+1 = step a := by
      apply Fin.ext
      rw [Fin.val_add, show (1 : Fin (m+2)).val = 1 from Nat.mod_eq_of_lt (show 1 < m+2 by omega)]
      rfl
    rw [eq]
    exact c.adj a
  refine ⟨⟨⟨g,?_⟩, c.inj⟩⟩
  intro a b hab
  rcases cycleGraph_adj.mp hab with h|h
  · rw [sub_eq_iff_eq_add'.mp h]
    exact (he b).symm
  · rw [sub_eq_iff_eq_add'.mp h]
    exact he a

private theorem cycle_arc_fwd (c : Cyc G S f) (i j : Fin n) (k : ℕ)
    (hk : k < n) (endpt : (i.val + k) % n = j.val) :
    ∃ L, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ verts f) ∧ ∃ h : L.length = k + 1,
      L[0]'(by omega) = f i ∧ L[L.length-1]'(by omega) = f j := by
  let t : Fin (k+1) → Fin n := fun a => ⟨(i.val + a.val) % n, Nat.mod_lt _ (by omega)⟩
  have ti : Function.Injective t := by
    intro a b he
    have e := congrArg Fin.val he
    dsimp [t] at e
    have aux (z : Fin (k+1)) : (i.val + z.val) % n =
        if i.val + z.val < n then i.val + z.val else i.val + z.val - n := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [aux, aux] at e
    split_ifs at e <;> exact Fin.ext (by omega)
  refine ⟨List.ofFn (f ∘ t),⟨List.nodup_ofFn.mpr (c.inj.comp ti),?_⟩,?_,
    List.length_ofFn,?_,?_⟩
  · rw [isChain_iff_get]
    intro a ha
    rw [List.length_ofFn] at ha
    have he : t ⟨a+1,ha⟩ = step (t ⟨a,by omega⟩) := by
      apply Fin.ext
      dsimp [t,step]
      rw [← Nat.add_assoc,Nat.mod_add_mod]
    simp only [List.getElem_ofFn,Function.comp_apply,he]
    exact c.adj _
  · intro x hx
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
    exact vm f _
  · simp only [List.getElem_ofFn,Function.comp_apply]
    exact congrArg f (Fin.ext (by simp [t,Nat.mod_eq_of_lt i.isLt]))
  · simp only [List.getElem_ofFn,Function.comp_apply,List.length_ofFn,Nat.add_sub_cancel]
    exact congrArg f (Fin.ext endpt)

private theorem cycle_arc (c : Cyc G S f) (i j : Fin n) (k : ℕ)
    (hk : k < n) (endpt : (i.val + k) % n = j.val ∨ (j.val + k) % n = i.val) :
    ∃ L, IsSimplePath G L ∧ (∀ x ∈ L, x ∈ verts f) ∧ ∃ h : L.length = k + 1,
      L[0]'(by omega) = f i ∧ L[L.length-1]'(by omega) = f j := by
  rcases endpt with h|h
  · exact cycle_arc_fwd c i j k hk h
  obtain ⟨L,p,m,l,a,b⟩ := cycle_arc_fwd c j i k hk h
  refine ⟨L.reverse,isSimplePath_reverse p,fun x hx => m x (List.mem_reverse.mp hx),
    by simpa,?_,?_⟩
  · simpa [List.getElem_reverse] using b
  · rw [List.getElem_reverse]
    convert a using 2
    simp [List.length_reverse]

/-- An ear has length in edges; a single edge is allowed. -/
def OnEar (G : SimpleGraph V) (S C : Finset V) (x y : V) (l : ℕ) : Prop :=
  ∃ (P : List V), IsSimplePath G P ∧ (∀ v ∈ P, v ∈ S) ∧
    ∃ len : 2 ≤ P.length, P.length = l + 1 ∧ P[0]'(by omega) = x ∧
      P[P.length - 1]'(by omega) = y ∧
      ∀ t : ℕ, 0 < t → ∀ ht : t+1 < P.length, P[t]'(by omega) ∉ C

variable [DecidableRel G.Adj] {i j : Fin n} {l d : ℕ}

theorem OnEar.close (ear : OnEar G S (verts f) (f i) (f j) l) (c : Cyc G S f)
    (hp : 0 < d) (hk : d < n)
    (endpt : (i.val + d) % n = j.val ∨ (j.val + d) % n = i.val)
    (hl : 3 ≤ l + d) : HasC G S (l + d) := by
  obtain ⟨P,path,mem,len,eq,fst,lst,inside⟩ := ear
  obtain ⟨L,p,m,ll,a,b⟩ := cycle_arc c i j d hk endpt
  let C := L ++ (P.reverse.tail.take (P.length - 2))
  have cyc : IsSimpleCycle G C := isSimpleCycle_of_two_paths p path
    (by omega) len (by omega) (a.trans fst.symm) (b.trans lst.symm)
    (fun x hx t ht ht' eq => inside t ht ht' (eq.symm ▸ m _ hx))
  have cl : C.length = P.length - 1 + d := by
    simp only [C,List.length_append,List.length_take,List.length_tail,List.length_reverse]; omega
  have cm (v : V) (hv : v ∈ C) : v ∈ S := by
    rcases List.mem_append.mp hv with h|h
    · exact c.sub (m _ h)
    exact mem _ (List.mem_reverse.mp (List.mem_of_mem_tail (List.mem_of_mem_take h)))
  rw [show l + d = C.length by omega]
  exact ⟨C.get, List.nodup_iff_injective_get.mp cyc.2.1,
    fun i => cm _ (List.get_mem _ _), cyc.2.2⟩

/-- A longest cycle in a putative graph with no long even cycle. -/
structure Peak (G : SimpleGraph V) (S : Finset V) (k : ℕ) {n : ℕ} (f : Fin n → V)
    : Prop extends Cyc G S f where
  size : 2 ≤ n
  base : 3 ≤ k
  longest : ∀ t, HasC G S t → t ≤ n
  absent : ∀ t, 2*k ≤ t → Even t → ¬ HasC G S t

namespace Peak

variable (h : Peak G S k f)
include h

theorem odd (hn : 2*k ≤ n) : n % 2 = 1 := by
  have ha : ¬ Even n := fun e => h.absent n hn e ⟨f,h.toCyc⟩
  rw [Nat.even_iff] at ha
  omega

theorem arc_bound (ear : OnEar G S (verts f) (f i) (f j) l)
    (hp : 0 < d) (hk : d < n)
    (endpt : (i.val + d) % n = j.val ∨ (j.val + d) % n = i.val) :
    l + d ≤ n ∧ ((l+d) % 2 = 0 → l+d < 2*k) := by
  have := h.size
  have := h.base
  by_cases len : 3 ≤ l+d
  · have c := ear.close h.toCyc hp hk endpt len
    exact ⟨h.longest _ c, fun he => lt_of_not_ge fun hle =>
      h.absent _ hle (Nat.even_iff.mpr he) c⟩
  omega

theorem bounds (ear : OnEar G S (verts f) (f i) (f j) l) (hij : i.val < j.val ∨ j.val < i.val)
    (hd : d = j.val - i.val ∨ d = i.val - j.val) (pos : 0 < d) :
    l ≤ d ∧ l ≤ n-d ∧ ((l+d) % 2 = 0 → l+d < 2*k) ∧
    ((l+(n-d)) % 2 = 0 → l+(n-d) < 2*k) := by
  have lt : d < n := by omega
  have aux (a b : Fin n) (e : a.val + d = b.val) :
      (a.val + d) % n = b.val ∧ (b.val + (n-d)) % n = a.val := by
    constructor
    · rw [e, Nat.mod_eq_of_lt b.isLt]
    rw [show b.val + (n-d) = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have endpts : ((i.val + d) % n = j.val ∨ (j.val + d) % n = i.val) ∧
      ((i.val + (n-d)) % n = j.val ∨ (j.val + (n-d)) % n = i.val) := by
    rcases hij with hij|hij
    · have e := aux i j (by omega)
      exact ⟨.inl e.1, .inr e.2⟩
    have e := aux j i (by omega)
    exact ⟨.inr e.1, .inl e.2⟩
  have a := h.arc_bound ear pos lt endpts.1
  have b := h.arc_bound ear (by omega : 0 < n-d) (by omega) endpts.2
  exact ⟨by omega, by omega, a.2, b.2⟩

theorem short {x y : V} (hx : x ∈ verts f) (hy : y ∈ verts f)
    (ear : OnEar G S (verts f) x y l) : l < k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := by
    rintro rfl
    obtain ⟨P,sp,_,len,_,a,b,_⟩ := ear
    have := sp.1.getElem_inj_iff.mp (a.trans b.symm)
    omega
  have lt : i.val < j.val ∨ j.val < i.val := by omega
  obtain ⟨d,hd,dp⟩ : ∃ d, (d = j.val-i.val ∨ d = i.val-j.val) ∧ 0 < d := by
    rcases lt with aux|aux
    · exact ⟨_, .inl rfl, by omega⟩
    exact ⟨_, .inr rfl, by omega⟩
  obtain ⟨a,b,e,g⟩ := h.bounds ear lt hd dp
  by_cases hn : 2*k ≤ n
  · have := h.odd hn
    omega
  omega

theorem rotate [NeZero n] (x : V) (hx : x ∈ verts f) :
    ∃ g : Fin n → V, Peak G S k g ∧ g 0 = x ∧ verts g = verts f := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  let g (i : Fin n) := f (a + i)
  have inj : Function.Injective g := fun _ _ e => add_left_cancel (h.inj e)
  have adj (i : Fin n) : G.Adj (g i) (g (step i)) := by
    have e : a + step i = step (a+i) := by
      apply Fin.ext
      simp only [Fin.val_add,step,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
    unfold g
    rw [e]
    exact h.adj _
  refine ⟨g,⟨⟨inj,fun i => h.mem _,adj⟩,h.size,h.base,h.longest,h.absent⟩,
    by simp [g],?_⟩
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun _ _ => vm f _
  rw [vc inj,vc h.inj]

end Peak
end Even556
