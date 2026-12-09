import OMAReductions.R_mo_506803_R1_H3_R1

/-
A polynomial identity in the two integer parameters r and t.
The input equality W = n d² supplies the denominator directly.
-/
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_506803_R1_H3_R1.H1 := by
  intro n r t d hd hw
  let q := r^2+r+1
  let u := q*(r+1)^2
  let v := r^4+1
  let l := (r^2-1)*q
  let j := 3*r^4+8*r^3+12*r^2+8*r+3
  let e := 2*r^4-r^3-r+2
  let W := q*(u*t^2-v)^2+j*t*((r+1)^2*e*t-(r^2-1)*(u*t^2+v))
  let x := u*t^2+(r+1)*v*t-r*v
  let y := r*u*t^2-(r+1)*v*t-v
  let z := (r+1)*(u*t^2-2*l*t+v)
  refine ⟨x,y,z,d,hd,?_⟩
  have key : x^4+y^4+z^4 = 2*W^2 := by
    dsimp [x,y,z,W,q,u,v,l,j,e]
    ring
  change W = (n:ℤ)*d^2 at hw
  rw [key,hw]
  ring
