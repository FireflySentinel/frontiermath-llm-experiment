\\ Class groups of three real quadratic fields with 3-rank 8.
\\ quadclassunit's default parameters make the result provably correct under GRH (Grenie-Molteni bound).
default(parisize, "512M");
L = [1134897435860298177823566509437976898876, 1526570759855988856806058560360692893, 91132661084031010409193359029022901];
for (i = 1, #L, D = L[i]; q = quadclassunit(D); print(D, "  fundamental=", isfundamental(D), "  cyc=", q.cyc, "  3-rank=", #select(x -> x % 3 == 0, q.cyc)));
quit;
