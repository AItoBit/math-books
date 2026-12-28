---
title: "Cinco ecuaciones y ocho incógnitas"
subtitle: "De la eliminación al teorema de rango y nulidad"
lang: es
---

# ¿Se pueden recuperar las ocho cantidades?

Un instrumento suma por parejas ocho cantidades desconocidas. Registra las cuatro sumas y, como control, vuelve a medir la suma de las dos primeras parejas juntas. Las lecturas son $3,4,2,5,7$. Un segundo instrumento recoge $3,4,2,5,8$. ¿Puede una misma regla de medida dar ambos resultados, aunque cambien las cantidades?

La quinta lectura debería ser $3+4=7$. El segundo registro es imposible si las medidas son exactas. El primero plantea otra dificultad. Si se aumenta en una unidad la primera cantidad y se disminuye en una la quinta, ninguna lectura cambia.

**Dos preguntas guían la resolución.** ¿Son compatibles los datos? Si lo son, ¿cuántas decisiones independientes quedan por tomar?

Supondremos que los cálculos son exactos y que las incógnitas recorren libremente un cuerpo $K$. Empezaremos con $K=\mathbb R$ y después trabajaremos en el cuerpo de dos elementos. No imponemos positividad ni cotas a las cantidades. Las restricciones físicas adicionales podrían reducir el conjunto de soluciones.

Basta saber sustituir en una ecuación para empezar. En la segunda parte usaremos que una base es una familia linealmente independiente que genera el espacio, y que en dimensión finita el número de vectores de una base es la dimensión.

# 1. Qué conserva una operación de fila

Tomemos dos ecuaciones más pequeñas.

$$
x+y=3,\qquad 2x+3y=7.
$$

Al restar dos veces la primera fila de la segunda, el coeficiente de $x$ se anula, el de $y$ queda en $3-2=1$ y el término independiente en $7-6=1$. Conservamos $x+y=3$ y obtenemos $y=1$. Se sigue que $x=2$. La sustitución confirma que la pareja funciona. Para probar que hemos encontrado **todas** las soluciones, basta observar que sumar de nuevo dos veces la primera fila recupera la segunda.

En el [capítulo 4](https://aitobit.github.io/math-books/read/linear-algebra/4/), [`f04Replace`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1246) (p. 471) recoge el paso intermedio y [`f04Intersection`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1131) (p. 31) identifica la solución real.

## Una prueba que sirve para cualquier candidato

El **residuo** de una ecuación es su lado izquierdo menos su lado derecho, evaluado en el candidato. Llamemos $r$ y $s$ a los dos residuos. Para cualquier escalar $c$ se cumple

$$
(r=0\ \land\ s=0)
\quad\Longleftrightarrow\quad
(r=0\ \land\ s+cr=0).
$$

Si los dos residuos se anulan, también se anula la suma. Recíprocamente, en cuanto sabemos que $r=0$, podemos recuperar $s=(s+cr)-cr=0$. La equivalencia vale para cada candidato. Por eso vale para todo el conjunto de soluciones.

El teorema [`rowReplace`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1151) (p. 32) expresa esta equivalencia. La identidad inversa aparece en [`f04Reverse`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1220) (p. 470) y el caso $c=-3$ en [`warmup4`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1109) (p. 470). También podemos permutar dos ecuaciones, pues solo cambia el orden de las comprobaciones. Para multiplicar una fila por un escalar necesitamos que sea distinto de cero, como exige [`f04Scale`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1233) (p. 470).

**Un caso límite.** En $x+y=a$ y $x+by=c$ queda $(b-1)y=c-a$. Sobre los reales, si $b\ne1$, obtenemos $y=(c-a)/(b-1)$ y $x=a-y$. Si $b=1$, el lado izquierdo se anula. Solo hay solución cuando $c=a$, y en ese caso cualquier $y$ sirve. La separación de casos se puede leer en [`pivotDichotomy`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1166) (p. 676).

# 2. De cinco lecturas a cuatro parámetros

Escribamos el modelo completo, con $b=(b_1,\ldots,b_5)$ para las lecturas.

$$
\begin{aligned}
x_1+x_5 &= b_1,\\
x_2+x_6 &= b_2,\\
x_3+x_7 &= b_3,\\
x_4+x_8 &= b_4,\\
x_1+x_2+x_5+x_6 &= b_5.
\end{aligned}
$$

Llamemos $A$ a la matriz de coeficientes. En la matriz ampliada $[A\mid b]$ restamos a la quinta fila primero la primera y después la segunda. El lado izquierdo se anula y la fila final expresa

$$
0=b_5-b_1-b_2.
$$

**Compatibilidad.** Si $b_5\ne b_1+b_2$, el sistema no tiene solución. Si $b_5=b_1+b_2$, basta tomar las cuatro primeras incógnitas iguales a las cuatro primeras lecturas y las demás iguales a cero. Hemos probado la necesidad y la suficiencia de la condición.

**Parametrización.** En el caso compatible elegimos libremente $x_5=s$, $x_6=t$, $x_7=u$ y $x_8=v$. De las cuatro primeras filas resulta

$$
x=(b_1-s,\ b_2-t,\ b_3-u,\ b_4-v,\ s,\ t,\ u,\ v).
$$

Toda elección satisface también la quinta fila. A la inversa, de una solución recuperamos sus parámetros leyendo sus últimas cuatro coordenadas. Así sabemos que no falta ninguna solución y que ninguna se cuenta dos veces.

Para las lecturas $3,4,2,5,7$ obtenemos, por ejemplo,

$$
(3,4,2,5,0,0,0,0)
\quad\text{y}\quad
(2,4,2,5,1,0,0,0).
$$

La resta de estas dos soluciones da un cambio de entrada que el instrumento no detecta. ¿Cómo contar todos los cambios independientes sin volver a resolver el sistema para cada lectura?

# 3. Lo que mide el rango

Sea $T:K^8\to K^5$ la aplicación lineal $T(x)=Ax$. Su **imagen** es el conjunto de lecturas posibles. Su **núcleo** consta de las entradas que producen la lectura cero. El **rango** es la dimensión de la imagen y la **nulidad** es la dimensión del núcleo.

En nuestro ejemplo la imagen es exactamente

$$
\{(a,b,c,d,a+b):a,b,c,d\in K\}.
$$

La aplicación que envía $(a,b,c,d)$ a esa quíntupla es lineal y tiene por inversa sobre la imagen la proyección en las cuatro primeras coordenadas. Luego el rango es cuatro. Si $e_i$ denota el vector con un uno en la posición $i$ y ceros en las demás, el núcleo tiene por base

$$
e_5-e_1,\quad e_6-e_2,\quad e_7-e_3,\quad e_8-e_4.
$$

Para ver que generan, basta poner todas las lecturas a cero en la parametrización. Para ver que son independientes, basta examinar las últimas cuatro coordenadas de una combinación que dé cero. Sus cuatro coeficientes deben anularse.

## Teorema de rango y nulidad

Sea $T:V\to W$ una aplicación lineal sobre $K$ con $V$ de dimensión finita. Entonces

$$
\dim(\operatorname{im}T)+\dim(\ker T)=\dim V.
$$

**Demostración.** Tomemos una base $k_1,\ldots,k_s$ del núcleo y completémosla con $u_1,\ldots,u_r$ hasta formar una base de $V$. Al aplicar $T$ al desarrollo de un vector en esta base, todos los términos en $k_j$ desaparecen. Por tanto, los $T(u_i)$ generan la imagen.

Si $\sum_i a_iT(u_i)=0$, entonces $\sum_i a_i u_i$ pertenece al núcleo. Podemos escribir ese vector como $\sum_j b_j k_j$. Al restar ambos desarrollos obtenemos una combinación nula de vectores de la base de $V$. La independencia obliga a que todos los coeficientes sean cero. Por ello los $T(u_i)$ forman una base de la imagen. Contando los vectores de la base de partida obtenemos $r+s=\dim V$.

La identidad figura en [`rankNullity`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4838) (p. 89). Solo se exige dimensión finita en el dominio. Del mismo argumento sale la cota del rango por la dimensión del dominio, recogida en [`rankBoundInput`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5037) (p. 91).

## La fibra de una lectura

La **fibra** sobre $b$ es el conjunto de entradas $x$ tales que $T(x)=b$. Si existe una solución $p$, entonces

$$
T(x)=b\quad\Longleftrightarrow\quad
T(x-p)=0\quad\Longleftrightarrow\quad x\in p+\ker T.
$$

Restar $p$ lleva la fibra al núcleo. Sumar $p$ deshace la operación. Esta biyección, [`nonemptyFiberKernel`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5143) (p. 686), funciona incluso en dimensión infinita. Si $b\ne0$, la fibra no contiene al vector cero y por eso no es un subespacio.

En el ejemplo más pequeño $T(x,y,z)=(x+y,z)$, toda lectura $(a,b)$ se alcanza con $(a,0,b)$. Su fibra es $(a,0,b)+t(-1,1,0)$. El núcleo admite también el generador opuesto $(1,-1,0)$. Compárese [`f17Onto`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4808) (p. 88), [`f17Kernel`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4813) (p. 684) y [`translatedKernelFiber`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4928) (p. 685).

# 4. La respuesta para cualquier matriz de cinco por ocho

La imagen está contenida en $K^5$, así que su dimensión $r$ es a lo sumo cinco. El teorema da $\dim(\ker T)=8-r\ge3$, incluso cuando la lectura pedida es imposible. El caso real de la cota se encuentra en [`invisibleDirections`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4854) (p. 684).

- Si $b$ está fuera de la imagen, hay **cero soluciones**. Véase [`fiveByEightOutside`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4913) (p. 90).
- Si $b$ pertenece a la imagen, elegimos una solución $p$ y una base del núcleo. Las coordenadas de $x-p$ en esa base dan exactamente **$8-r$ parámetros libres**. Véase [`fiveByEightFiber`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4877) (p. 685).
- Cuando el rango vale cuatro, [`f17FiveByEight`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4951) (p. 493) da la nulidad cuatro. Para obtener la parametrización hace falta además el paso anterior, que utiliza la solución $p$.

Sobre los reales, tomemos un vector no nulo $d$ del núcleo. La recta $p+td$ entera da la misma lectura. Si $p+td=p+sd$, resulta $(t-s)d=0$ y, como $d\ne0$, necesariamente $t=s$. Así hay infinitas soluciones. La prueba de [`lineOfSolutions`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5054) (p. 686) construye tal recta. El enunciado formal solo garantiza una función inyectiva de los reales en la fibra. Para el mapa cero también serviría una parábola inyectiva, de modo que la forma de recta aporta información adicional.

## Qué cambia en el cuerpo de dos elementos

En $\mathbb F_2$ se cumple $1+1=0$ y restar equivale a sumar. Cada parámetro admite dos valores. Para nuestro instrumento de rango cuatro hay $2^4=16$ lecturas posibles, pues el quinto bit lo determinan los dos primeros. De las $2^5=32$ lecturas concebibles, las otras dieciséis son incompatibles.

Cada lectura posible tiene $2^{8-4}=16$ entradas distintas. El recuento cuadra con las $16\cdot16=256$ entradas de ocho bits. Obsérvese la diferencia entre elegir una lectura y contar las entradas que producen una lectura ya fijada.

En un cuerpo finito de $q$ elementos, cada una de las $8-r$ coordenadas libres permite $q$ elecciones independientes. La unicidad de las coordenadas da exactamente $q^{8-r}$ soluciones por lectura alcanzable. Véanse [`fiveByEightCount`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4906) (p. 685), su generalización [`finiteFiberCount`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5165) (p. 686) y el caso binario [`binaryFiberCount`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5187) (p. 687).

# 5. Ejercicios resueltos

## Inicial · Recuperar una fila

En el sistema real $x+y+z=6$, $2x+3y+z=11$, $x+2y+3z=14$, elimina $x$ en las dos últimas ecuaciones. ¿Qué operación permite recuperar las originales?

**Solución.** Restamos dos veces la primera a la segunda y una vez la primera a la tercera. Quedan $y-z=-1$ e $y+2z=8$. Su diferencia da $3z=9$, luego $z=3$, $y=2$, $x=1$. Para invertir la eliminación sumamos los múltiplos de la primera que antes restamos. El ejemplo [`threeRowEquivalence`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1185) (p. 676) comprueba ambas implicaciones.

## Intermedio · El mismo sistema en dos cuerpos

Resuelve $2x-y=4$ y $6x+y=12$ sobre $\mathbb R$ y sobre $\mathbb F_2$. Localiza el paso en que se separan ambos razonamientos.

**Solución.** Mantener la primera fila y sumar ambas en la segunda da $8x=16$ en los dos cuerpos. En los reales dividimos por ocho y obtenemos $(2,0)$, como en [`f04Solve`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1208) (p. 470). En $\mathbb F_2$ la segunda fila expresa $0=0$ y la primera da $y=0$. Hay dos soluciones, $(0,0)$ y $(1,0)$. La suma de filas sigue siendo reversible. La división por ocho es el paso que deja de ser válido.

## Avanzado · Una modificación del instrumento

Conserva las cuatro primeras ecuaciones del instrumento y añade $2x_8$ al lado izquierdo de la quinta. Calcula el rango y el número de parámetros para cada lectura posible sobre los dos cuerpos.

**Solución.** Al restar las filas primera y segunda de la última se obtiene $2x_8=b_5-b_1-b_2$. En los reales toda lectura permite despejar $x_8$ y después $x_4=b_4-x_8$. Quedan libres $x_5,x_6,x_7$. La imagen llena $\mathbb R^5$, el rango es cinco y la nulidad tres. En $\mathbb F_2$ el nuevo término se anula siempre. Recuperamos el instrumento original, de rango cuatro, con dieciséis entradas por lectura alcanzable.

## Transferencia · Más salidas

Añade otra salida que repita la primera lectura de una aplicación real de rango cinco con ocho entradas y cinco salidas. ¿Queda una incógnita libre menos?

**Solución.** La nueva imagen consta de las quíntuplas originales seguidas de una copia de su primera coordenada. Borrar la copia invierte linealmente esa ampliación en la imagen. El rango sigue siendo cinco y la nulidad sigue siendo tres. El cálculo con seis salidas corresponde a [`fiveFromEight`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5084) (p. 92).

# 6. Errores que conviene detectar

**Sustituir ambas filas por la suma.** Los residuos $2$ y $-2$ fallan por separado y producen dos ceros al sumarlos en ambos órdenes. Se ha perdido información. Véase [`transfer4`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L1264) (p. 471).

**Confundir nulidad con compatibilidad.** El mapa real $(x,y,z)\mapsto(x+y,0)$ tiene un núcleo de dimensión dos. La fibra sobre $(a,b)$ está vacía si $b\ne0$ y, si $b=0$, es el conjunto de ternas $(a-s,s,t)$. Véase [`flatSensor`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5119) (p. 495).

**Restar el rango de la dimensión de salida.** Una aplicación de $\mathbb R^7$ a $\mathbb R^5$ con nulidad tres tiene rango $7-3=4$, como en [`f17Rank`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4968) (p. 493). Si el dominio tiene dimensión mayor que el destino, la nulidad es positiva y la aplicación no puede ser inyectiva. Véanse [`f17Impossible`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L4984) (p. 494) y [`noPlaneInjection`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5101) (p. 494).

**Olvidar la dimensión finita.** Un subespacio propio de un espacio de dimensión finita tiene dimensión estrictamente menor, pues se puede añadir a su base un vector exterior. Para un endomorfismo real de dimensión finita, esto y la fórmula de rango y nulidad hacen equivalentes inyectividad y sobreyectividad, como en [`f17End`](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/MathBooks/LinearAlgebra.lean#L5001) (p. 494). En el espacio de todas las sucesiones reales, insertar un cero al principio es una aplicación lineal inyectiva que omite las sucesiones cuyo primer término es uno. Su imagen es propia y, sin embargo, isomorfa al espacio de partida.

# 7. Lecturas y comprobaciones

Las páginas junto a cada declaración corresponden a los **listados de Lean de la edición original de 749 páginas**. Los enlaces llevan al código del libro en la revisión consultada. El [índice de verificación](https://github.com/AItoBit/math-books/blob/f08a2dd0711e6e9438738aa393b8a5f29613f442/Year%201/Semester%201/linear-algebra/verification.json) registra las declaraciones. Los ejemplos del instrumento con sumas por parejas y su modificación son desarrollos didácticos de esta guía. Los enlaces documentan las herramientas generales que emplean.

Para repasar en el [PDF original](https://aitobit.github.io/math-books/books/LinearAlgebra.pdf), sigue esta ruta.

- **Operaciones.** Capítulo 1, *Scalars and proof*, p. 20. Capítulo 4, *Elimination as an equivalence*, p. 31. Capítulo 5, *Pivots and free parameters*, p. 34.
- **Bases.** Capítulo 13, *Independence and exchange*, p. 63. Capítulo 14, *Bases and coordinate maps*, p. 70.
- **Interpretación.** Capítulo 16, *Linear maps and fibers*, p. 80. Capítulo 17, [*Rank and nullity*](https://aitobit.github.io/math-books/read/linear-algebra/17/), p. 88. El taller 19 pregunta cuántas entradas producen una misma lectura.

**Prueba de salida.** Si solo recuerdas que hay cinco ecuaciones y ocho incógnitas, ¿qué puedes asegurar? El núcleo tiene dimensión al menos tres. Para saber si existe solución necesitas comprobar el segundo miembro. Para saber exactamente cuántos parámetros libres tiene una fibra no vacía necesitas conocer el rango.
